module

public import ProverX64V3Clmul.Ntt.Transform.TransposeCuts
public import ProverX64V3Clmul.Ntt.Transform.Walks
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Div
public import Elf.X64.Sym.Cfg.Div
public meta import ProverX64V3Clmul.Ntt.Transform.TransposeCuts
public meta import ProverX64V3Clmul.Ntt.Transform.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Div
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Transform

/-!
# `transform`: the walks of the transpose's setup, from `c196r` to the call at 290

`w196` ends at six stops (1579, 1554, 1584, 1589, 1596, 1601) or at the division at 233. `w234`, after it, ends at the
stop 1608 or at a division: 278 (`divl %r10d`) or 272 (`divq %r10`). `w279` and `w273`, after those, end at the call.
The divisions' ghosts (quotient, remainder) are `56`, `57` (233), `58`, `59` (278) and `60`, `61` (272).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Ntt.AdditiveNttF64Transform

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

sym_walk w196 := run code jt cuts c196r.i c196r.S

sym_walk w234 := run code jt cuts 234 (afterDiv 56 57 w196.S6)

sym_walk w279 := run code jt [290] 279 (afterDiv 58 59 w234.S1)

sym_walk w273 := run code jt [290] 273 (afterDiv 60 61 w234.S2)

/-- The ghosts of the edge into `c290`: R14 the task count, and the closure's values (`tlmWords`). -/
def σ290 (S : SState) : List (Nat × Sym) :=
  [(31, regV S .r14), (62, memV S 0 128), (63, memV S 0 152), (64, memV S 0 192), (65, memV S 0 208),
    (66, memV S 0 216), (67, memV S 0 224), (68, memV S 0 232), (69, memV S 0 352), (78, memV S 0 360),
    (79, memV S 0 200)]

theorem w279_0 : edgeOk2 (σ290 w279.S0) c196r c290 7 w279.S0 limF = true := by
  decide +kernel

theorem w273_0 : edgeOk2 (σ290 w273.S0) c196r c290 7 w273.S0 limF = true := by
  decide +kernel

/-- `log_d - start`, the shift count of the walks from `c196r`. -/
def mS : Sym := .bin .and .W32 (.bin .sub .W64 (.var 21) (.var 2)) (.lit 63)

/-- The message's rows, `1 << (log_d - start)`. -/
def rowsS : Sym := .bin .shl .W64 (.lit 1) mS

/-- `4096 / num_ntts` (the low 16 bits of ghost `56`, 233's quotient) rounded down to a power of two. -/
def ppS : Sym := .bin .shr .W64 (.lit 9223372036854775808) (.un .clz .W64 (.un (.zext .W16) .W32 (.var 56)))

/-- A tile's rows: the message's rows, at most `ppS`. -/
def tileS : Sym := .ite (.cmp .ult .W64 rowsS ppS) rowsS ppS

/-- `stream`: the output's words are at least `2^23`. -/
def streamS : Sym := .ite (.not (.cmp .ult .W64 (.bin .shl .W64 (.load 1 16 8) mS) (.lit 8388608))) (.lit 1) (.lit 0)

/-- The ghosts of the edge into `c290`, R14 the task count `r14`. -/
def σ290v (r14 : Sym) : List (Nat × Sym) :=
  [(31, r14), (62, .bin .sub .W64 (.load 1 16 8) (.load 3 24 8)), (63, tileS), (64, streamS), (65, rowsS),
    (66, .load 1 0 8), (67, .bin .mul .W64 tileS (.load 1 16 8)), (68, .bin .shl .W64 (.load 1 16 8) mS),
    (69, .load 3 8 8), (78, .load 3 16 8), (79, .load 1 16 8)]

/-- The task count from a division's quotient `q` and remainder `r`: `q + 1 - (r < 1)`. -/
def r14S (q r : Sym) : Sym :=
  .bin .sub .W64 (.bin .sub .W64 q (.lit 18446744073709551615)) (.ite (.cmp .ult .W64 r (.lit 1)) (.lit 1) (.lit 0))

/-- The registers at the division 233 (`divw %di`): `4096` in AX over the lanes' words, by `num_ntts`. -/
theorem w196_regs : w196.S6.reg .rax = some (.bin .merge .W16 (.bin .shl .W64 (.load 3 24 8) mS) (.lit 4096)) ∧
    w196.S6.reg .rdx = some (.lit 0) ∧ w196.S6.reg .rdi = some (.load 1 16 8) := by
  decide +kernel

/-- The registers at the divisions 278 (`divl %r10d`, `w234.S1`) and 272 (`divq %r10`, `w234.S2`): the output's words
by a tile's. -/
theorem w234_regs : w234.S1.reg .rax = some (.un .trunc .W32 (.bin .shl .W64 (.load 1 16 8) mS)) ∧
    w234.S1.reg .rdx = some (.lit 0) ∧ w234.S1.reg .r10 = some (.bin .mul .W64 tileS (.load 1 16 8)) ∧
    w234.S2.reg .rax = some (.bin .shl .W64 (.load 1 16 8) mS) ∧ w234.S2.reg .rdx = some (.lit 0) ∧
    w234.S2.reg .r10 = some (.bin .mul .W64 tileS (.load 1 16 8)) := by
  decide +kernel

/-- The ghosts of the two edges into `c290`. -/
theorem σ290_vals : σ290 w279.S0 = σ290v (r14S (.un .trunc .W32 (.var 58)) (.var 59)) ∧
    σ290 w273.S0 = σ290v (r14S (.var 60) (.var 61)) := by
  decide +kernel

/-- The divisions of the setup. -/
theorem code_div196 : code[233]? = some (divwDir .rdi) ∧ code[278]? = some (divDir .W32 .r10) ∧
    code[272]? = some (divDir .W64 .r10) := by
  decide +kernel

/-- `c196r`'s state reads none of the divisions' ghosts. -/
theorem c196r_free : stFree (some 56) c196r.S = true ∧ stFree (some 57) c196r.S = true ∧
    stFree (some 58) c196r.S = true ∧ stFree (some 59) c196r.S = true ∧ stFree (some 60) c196r.S = true ∧
    stFree (some 61) c196r.S = true := by
  decide +kernel

/-- Directive 290 is the call of `__tls_get_addr@PLT`. -/
theorem code_tls290 : code[290]? =
    some (.instr (.regular .W64 .W64
      (.call (.rel (.sub (.label "__tls_get_addr@PLT") .after_current_instruction))))) := by
  decide +kernel

/-- RSP and RDI at the call. -/
theorem c290_regs : c290.S.reg .rsp = some (.ptr 0 8) ∧
    c290.S.reg .rdi = some (.label ProverAsm.Runtime.inTaskTlsIndexLabel) := by
  decide +kernel

end

end ProverX64V3Clmul.Ntt.Transform
