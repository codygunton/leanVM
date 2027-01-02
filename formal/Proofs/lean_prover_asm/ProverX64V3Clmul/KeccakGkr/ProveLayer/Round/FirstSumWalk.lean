module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.SumWalk
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.SumWalk
import ProverAsm.Heavy

/-!
# The sums of the first table's slots: the walks (x86-64)

After the first table's dispatch (`5327`) the code adds the slots' sums, `72` words each, in a buffer at `2432`:

- `xaRun`, `xbRun`: the buffer is cleared; the loop's registers;
- `xcRun` to `xjRun`: a turn (`5361`): the slot is copied, its buffer is freed, and its sums are added in three copies; an empty slot adds nothing;
- `xkRun`, `xlRun`: the slots are freed, and the sums go to `11456` (`5465`).
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ToRound
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer

set_option Elab.async false

@[expose] public section

/-- `memcpy`'s address is in RBX. -/
abbrev mcB : List (Reg64 × Sym) := [(.rbx, .label "memcpy")]

/-- At a call of `memcpy` of `n` bytes, before directive `i`. -/
def toCq (i n : Nat) (d s : Sym) (rs : List (Reg64 × Sym)) : To := { stop := .call "memcpy" i, rsp := 8, regs := [(.rdi, d), (.rsi, s), (.rdx, .lit n)] ++ rs }

def toXA : To := { stop := .call "memset" 5331, rsp := 8, regs := [(.rdi, .ptr 0 2448), (.rsi, .lit 0), (.rdx, .lit 576)] ++ keepRs [.r12] }

abbrev x0C : SBool := .cmp .eq .W64 (.bin .and .W64 (.reg .r12) (.reg .r12)) (.lit 0)
def toXB : List To := [{ stop := .at 5454, conds := [(x0C, true)] },
  { stop := .at 5361, conds := [(x0C, false)], regs := [(.r15, fL 384), (.r13, .ptr 0 2448), (.rax, .label "memcpy")], words := [(0, 80, .bin .add .W64 (fL 384) (fL 64))], fr := [(80, 88)] }]

/-- The slot is copied from its sixth word on; the capacities are in R13 and R12, the buffer at `32`. -/
def toXC : To := { toCq 5372 584 (.ptr 0 5328) (.bin .add .W64 (.reg .r15) (.lit 40)) ([(.r13, .load 1 0 8), (.r12, .load 1 24 8), (.r14, .reg .r13)] ++ keepRs [.r15]) with
  words := [(0, 48, .load 1 32 8)], fr := [(48, 56)] }

abbrev xeC : SBool := .cmp .eq .W64 (.reg .r13) (.lit 18446744073709551615)
abbrev xcC : SBool := .cmp .eq .W64 (.bin .and .W64 (.reg .r13) (.reg .r13)) (.lit 0)
/-- An empty slot, or a full one, whose buffer is freed. -/
def toXD : List To := [{ stop := .at 5341, conds := [(xeC, true)], regs := keepRs [.r14, .r15] }, { stop := .at 5376, conds := [(xeC, false), (xcC, false)] },
  { stop := .at 5385, conds := [(xeC, false), (x0C, true)] },
  { stop := .call "free" 5385, rsp := 8, conds := [(xeC, false)], regs := [(.rdi, fL 32), (.r13, .reg .r14)] ++ keepRs [.r15] ++ mcB }]
/-- An empty slot adds nothing. -/
def toXM : To := toCq 5351 576 (.ptr 0 3024) (.reg .r14) ([(.r12, .ptr 0 3024), (.r13, .reg .r14)] ++ keepRs [.r15] ++ mcB)

def toXE : To := toCq 5391 576 (.ptr 0 11472) (.reg .r13) ([(.r14, .ptr 0 11472)] ++ keepRs [.r13, .r15] ++ mcB)
def toXG : To := toCq 5395 576 (.ptr 0 12048) (.ptr 0 5336) (keepRs [.r13, .r14, .r15] ++ mcB)
def toXH : To := { toCq 5351 576 (.ptr 0 3024) (.reg .r14) ([(.r12, .ptr 0 3024)] ++ keepRs [.r13, .r15] ++ mcB) with
  words := (List.range 72).map fun n ↦ (0, 11472 + 8 * n, .bin .xor .W64 (.load 0 (11472 + 8 * n) 8) (.load 0 (12048 + 8 * n) 8)), fr := [(11472, 12048)] }
def toXI : To := toCq 5356 576 (.reg .r13) (.reg .r12) (keepRs [.r13, .r15] ++ mcB)

abbrev xlC : SBool := .cmp .eq .W64 (.bin .add .W64 (.lit 640) (.reg .r15)) (fL 64)
def toXJ (b : Bool) : To := { stop := .at (if b then 5454 else 5361), conds := [(xlC, b)], regs := [(.r15, .bin .add .W64 (.lit 640) (.reg .r15)), (.rax, .label "memcpy")] ++ keepRs [.r13] }

abbrev xvC : SBool := .cmp .eq .W64 (fL 352) (.lit 0)
def toXK : List To := [{ stop := .at 5460, conds := [(xvC, true)] }, { stop := .call "free" 5460, rsp := 8, conds := [(xvC, false)], regs := [(.rdi, fL 384), (.r15, fL 96)] }]
def toXL : To := toCq 5465 576 (.ptr 0 11472) (.ptr 0 2448) (keepRs [.r15])

end

public section

theorem xaRun : ∃ lv, run code jumpTargets [] 5327 (sS [.got "memset"] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toXA].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem xbRun : ∃ lv, run code jumpTargets [5361, 5454] 5331 (sS [.got "memcpy"] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ toXB.any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem xcRun : ∃ lv, run code jumpTargets [] 5361 (sS [] [] [640] [(.rax, .label "memcpy")] [(.reg .r15, 1, 0)] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toXC].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem xdRun : ∃ lv, run code jumpTargets [5341, 5376, 5385] 5372 (sS [.got "free", .got "memcpy"] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ toXD.any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem xmRun : ∃ lv, run code jumpTargets [] 5341 (sS [.got "memcpy"] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toXM].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem xeRun : ∃ lv, run code jumpTargets [] 5385 (sS [] [] [] mcB [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toXE].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem xgRun : ∃ lv, run code jumpTargets [] 5391 (sS [] [] [] mcB [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toXG].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem xhRun : ∃ lv, run code jumpTargets [] 5395 (sS [] [] [] mcB [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toXH].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem xiRun : ∃ lv, run code jumpTargets [] 5351 (sS [] [] [] mcB [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toXI].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem xjRun : ∃ lv, run code jumpTargets [5361, 5454] 5356 (sS [] [] [] mcB [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toXJ true, toXJ false].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem xkRun : ∃ lv, run code jumpTargets [5460] 5454 (sS [.got "free"] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ toXK.any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem xlRun : ∃ lv, run code jumpTargets [] 5460 (sS [.got "memcpy"] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toXL].any (·.ok lf)) = true := ranOk_get (by heavy_decide)

end

#guard_axioms xaRun

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
