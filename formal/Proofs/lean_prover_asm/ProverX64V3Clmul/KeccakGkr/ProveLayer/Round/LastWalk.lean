module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.ZeroWalk
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.ZeroWalk
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.EvalWalk
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.EvalWalk
import ProverAsm.Heavy

/-!
# The last row: the walks (x86-64)

After the last round (`8188`) the code drops a `tracing` span, allocates the last row's block, and brings each of the `1600` entries of the table's row to the standard basis, by `24` lookups (`8229`).
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ToRound
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer

set_option Elab.async false

@[expose] public section

/-- The drop of an entered span. -/
abbrev spanL : Label := "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueNtNtCse17wdnk3MrT_7tracing4span11EnteredSpanECs1Q7I9Pn6ABD_14pcs_x86v3clmul"

/-- At the drop, the span's words copied; or at the panic of an empty table. -/
def toLA : List To := [{ stop := .at 10487, conds := [(.or (.cmp .ult .W64 (.reg .rdx) (.lit 4799)) (.cmp .eq .W64 (.reg .rdx) (.lit 4799)), true)] },
  { stop := .call spanL 8199, rsp := 8, regs := [(.rdi, .ptr 0 11472)], words := [(0, 11472, fL 1784)], fr := [(11472, 11512)] }]
def toLB : To := { stop := .call "malloc" 8202, rsp := 8, regs := [(.rdi, .lit 38400), (.r13, fL 584)] }

/-- After the allocation: refused, or at the loop. -/
def toLC : List To := [{ stop := .at 10710, conds := [(.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0), true)], fr := [(480, 488)] },
  { stop := .at 8229
    regs := [(.rdi, .lit 0), (.rcx, .lit 24), (.rdx, .lit 147456), (.rsi, .lit 16), (.rax, .ptr 1 16), (.r12, fL 320)] ++ keepRs [.r13]
    words := [(0, 480, .reg .rax)]
    fr := [(480, 488)] }]

/-- The entry's three words, in region `2` from position `j`. -/
def lwW (t : Nat) : Sym := .load 2 (12800 * t) 8
/-- One entry more: the loop's head or its end (`8263`). -/
def toLD (b : Bool) : To where
  stop := .at (if b then 8263 else 8229)
  regs := [(.rdi, .bin .add .W64 (.reg .rdi) (.lit 1)), (.rcx, .lit 24), (.rdx, .lit 147456), (.rsi, .lit 16), (.rax, .ptr 3 16)] ++ keepRs [.r12, .r13]
  words := (List.range 3).map fun t ↦ (1, 8 * t, zS 3 lwW t 24)
  fr := [(11472, 11496)]
  hp := [(1, [(0, 24)])]
  conds := [(.cmp .eq .W64 (.bin .add .W64 (.reg .rdi) (.lit 1)) (.lit 1600), b)]

/-- Where a turn reads and writes. -/
abbrev ldA : List (Sym × Nat × Int) := [(.bin .add .W64 (fL 464) (.bin .mul .W64 (.bin .add .W64 (.reg .rdi) (.bin .mul .W64 (.reg .rdi) (.lit 2))) (.lit 8)), 1, 0),
  (.bin .add .W64 (.reg .r13) (.bin .mul .W64 (.reg .rdi) (.lit 8)), 2, 0)]
/-- The start of a turn's walk. -/
def ldS : SState := sS [] [24] [25608, 147456] [(.rcx, .lit 24), (.rdx, .lit 147456), (.rsi, .lit 16), (.rax, .ptr 3 16)] ldA [] [] [] ((List.range 24).map fun j ↦ (zI lwW j, 766))

end

public section

theorem laRun : ∃ lv, run code jumpTargets [10487] 8188 (sS [] [] [] [] [] [] [] [] evA) = some lv ∧ lv.all (fun lf ↦ toLA.any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem lbRun : ∃ lv, run code jumpTargets [] 8199 (sS [.got "malloc"] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toLB].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem lcRun : ∃ lv, run code jumpTargets [8229, 10710] 8202 (sS [] [] [147456] [] [] [] [] [⟨0, 1600, 8, .ptr 1 0⟩, ⟨0, 1608, 8, .lit 24⟩] []) = some lv ∧ lv.all (fun lf ↦ toLC.any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem ldRun : ∃ lv, run code jumpTargets [8229, 8263] 8229 ldS = some lv ∧ lv.all (fun lf ↦ [toLD true, toLD false].any (·.ok lf)) = true := ranOk_get (by heavy_decide)

end

#guard_axioms ldRun

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
