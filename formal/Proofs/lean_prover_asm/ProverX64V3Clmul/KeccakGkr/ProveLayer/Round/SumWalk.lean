module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.SlotWalk
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.SlotWalk
import ProverAsm.Heavy

/-!
# The sums of the fold's slots: the walks (x86-64)

After the dispatch (`7231`) the code adds the slots' sums, `72` words each, in a buffer at `3008`:

- `uaRun`, `ubRun`: the buffer is cleared; the loop's registers;
- `ucRun` to `ujRun`: a turn (`7325`): the slot is copied, its buffer is freed, and its sums are added in three copies; an empty slot adds nothing;
- `ukRun`, `ulRun`: the slots are freed and the sums are copied to `2432`.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ToRound
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer

set_option Elab.async false

@[expose] public section

/-- `memcpy`'s address is in R13. -/
abbrev mcK : List (Reg64 × Sym) := [(.r13, .label "memcpy")]

/-- At a call of `memcpy` of `n` bytes, before directive `i`. -/
def toCp (i n : Nat) (d s : Sym) (rs : List (Reg64 × Sym)) : To := { stop := .call "memcpy" i, rsp := 8, regs := [(.rdi, d), (.rsi, s), (.rdx, .lit n)] ++ rs ++ mcK }

def toUA : To := { stop := .call "memset" 7236, rsp := 8, regs := [(.rdi, .ptr 0 3024), (.rsi, .lit 0), (.rdx, .lit 576), (.rbx, .ptr 0 3024)] ++ keepRs [.r12, .r13] }

abbrev t0C : SBool := .cmp .eq .W64 (.bin .and .W64 (.reg .r13) (.reg .r13)) (.lit 0)
def toUB : List To := [{ stop := .at 7347, conds := [(t0C, true)] },
  { stop := .at 7325, conds := [(t0C, false)], regs := [(.r15, fL 512)] ++ keepRs [.rbx] ++ mcK, words := [(0, 112, .bin .add .W64 (fL 512) (.reg .r12))], fr := [(112, 120)] }]

/-- The slot is copied; its first two words are in R14 and RBX. -/
def toUC : To := toCp 7332 584 (.ptr 0 49872) (.bin .add .W64 (.reg .r15) (.lit 16)) ([(.r14, .load 1 0 8), (.rbx, .load 1 8 8)] ++ keepRs [.r15])

abbrev emC : SBool := .cmp .eq .W64 (.reg .r14) (.lit 18446744073709551615)
abbrev ncC : SBool := .cmp .eq .W64 (.bin .and .W64 (.reg .r14) (.reg .r14)) (.lit 0)
def toUD : List To := [{ stop := .at 7340, conds := [(emC, true)], regs := keepRs [.r15] ++ mcK }, { stop := .at 7244, conds := [(emC, false), (ncC, true)] },
  { stop := .at 7336, conds := [(emC, false), (ncC, false)], regs := keepRs [.rbx, .r15] ++ mcK }]
/-- An empty slot adds nothing. -/
def toUM : To := toCp 7317 576 (.ptr 0 5328) (.ptr 0 3024) ([(.r12, .ptr 0 5328), (.rbx, .ptr 0 3024)] ++ keepRs [.r15])
/-- A full slot's buffer is freed. -/
def toUN : To := { stop := .call "free" 7338, rsp := 8, regs := [(.rdi, .reg .rbx)] ++ keepRs [.r15] ++ mcK }
def toUE : To := { stop := .at 7244, regs := keepRs [.r15] ++ mcK }

def toUF : To := toCp 7251 576 (.ptr 0 11472) (.ptr 0 3024) ([(.rbx, .ptr 0 11472), (.r14, .ptr 0 3024)] ++ keepRs [.r15])
def toUG : To := toCp 7255 576 (.ptr 0 12048) (.ptr 0 49880) (keepRs [.rbx, .r14, .r15])
def toUH : To := { toCp 7317 576 (.ptr 0 5328) (.reg .rbx) ([(.r12, .ptr 0 5328), (.rbx, .reg .r14)] ++ keepRs [.r15]) with
  words := (List.range 72).map fun n ↦ (0, 11472 + 8 * n, .bin .xor .W64 (.load 0 (11472 + 8 * n) 8) (.load 0 (12048 + 8 * n) 8)), fr := [(11472, 12048)] }
def toUI : To := toCp 7322 576 (.reg .rbx) (.reg .r12) (keepRs [.rbx, .r15])

abbrev lsC : SBool := .cmp .eq .W64 (.bin .add .W64 (.lit 640) (.reg .r15)) (fL 96)
def toUJ (b : Bool) : To := { stop := .at (if b then 7347 else 7325), conds := [(lsC, b)], regs := [(.r15, .bin .add .W64 (.lit 640) (.reg .r15))] ++ keepRs [.rbx] ++ mcK }

abbrev v0C : SBool := .cmp .eq .W64 (fL 480) (.lit 0)
def toUK : List To := [{ stop := .at 7352, conds := [(v0C, true)] }, { stop := .call "free" 7352, rsp := 8, conds := [(v0C, false)], regs := [(.rdi, fL 512)] ++ keepRs [.rbx] ++ mcK }]
def toUL : To := toCp 7357 576 (.ptr 0 2448) (.reg .rbx) []

end

public section

theorem uaRun : ∃ lv, run code jumpTargets [] 7231 (sS [.got "memset"] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toUA].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem ubRun : ∃ lv, run code jumpTargets [7325, 7347] 7236 (sS [.got "memcpy"] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ toUB.any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem ucRun : ∃ lv, run code jumpTargets [] 7325 (sS [] [] [640] mcK [(.reg .r15, 1, 0)] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toUC].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem udRun : ∃ lv, run code jumpTargets [7244, 7336, 7340] 7332 (sS [] [] [] mcK [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ toUD.any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem umRun : ∃ lv, run code jumpTargets [] 7340 (sS [] [] [] mcK [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toUM].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem unRun : ∃ lv, run code jumpTargets [] 7336 (sS [.got "free"] [] [] mcK [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toUN].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem ueRun : ∃ lv, run code jumpTargets [7244] 7338 (sS [] [] [] mcK [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toUE].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem ufRun : ∃ lv, run code jumpTargets [] 7244 (sS [] [] [] mcK [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toUF].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem ugRun : ∃ lv, run code jumpTargets [] 7251 (sS [] [] [] mcK [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toUG].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem uhRun : ∃ lv, run code jumpTargets [] 7255 (sS [] [] [] mcK [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toUH].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem uiRun : ∃ lv, run code jumpTargets [] 7317 (sS [] [] [] mcK [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toUI].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem ujRun : ∃ lv, run code jumpTargets [7325, 7347] 7322 (sS [] [] [] mcK [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toUJ true, toUJ false].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem ukRun : ∃ lv, run code jumpTargets [7352] 7347 (sS [.got "free"] [] [] mcK [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ toUK.any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem ulRun : ∃ lv, run code jumpTargets [] 7352 (sS [] [] [] mcK [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toUL].any (·.ok lf)) = true := ranOk_get (by heavy_decide)

end

#guard_axioms uaRun

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
