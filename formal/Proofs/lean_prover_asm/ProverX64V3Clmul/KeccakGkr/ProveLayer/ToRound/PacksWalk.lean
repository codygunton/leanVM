module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.ObjWalk
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.ToPoly
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.NewDef
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.ObjWalk
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.NewDef
import ProverAsm.Heavy

/-!
# The packs' weights of `RowMaps` in `prove_layer`, the walks (x86-64)

From the return of `eq_table` on the four skip challenges (`3711`) to the call of `calloc` for the images (`3957`). The code makes a list of the `16` weights in the power basis, frees `eq_table`'s, and puts the
words in the frame, `16` for each of the three words.

- `toOA`, `toOB`: the call of `malloc`, and the loop's head; `toOC`: a weight; `toOD`: the call of `free`; `toOE`: the words in the frame.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.RowsSums
open Round

set_option Elab.async false

@[expose] public section

/-- At the call of `malloc`. -/
def toOA : To where
  stop := .call "malloc" 3721
  rsp := 8
  regs := [(.rdi, .lit 384), (.rbx, fL 49864)]
  words := [(0, 816, .reg .r14), (0, 256, .lit 16)]
  fr := [(816, 824), (256, 264)]

/-- At the loop's head, or at `.L982`. -/
def toOB : To where
  stop := .at 3743
  regs := [(.rbx, .reg .rbx), (.rsi, .lit 0), (.rax, sA (.lit 16) (fL 1560)), (.rcx, .lit 24), (.rdx, .lit 147456)]
  words := [(0, 448, .reg .rax)]
  fr := [(448, 456)]
  conds := [(raxZ, false)]

/-- At `.L982`. -/
def toON : To := { toNull 10612 with fr := [(448, 456)] }

/-- There, the answer known. -/
def toOn : To := { stop := .at 10612, fr := [(448, 456)] }

/-- Word `t` of `eq_table`'s element. -/
abbrev elW (t : Nat) : Sym := .load 2 (8 * t) 8

/-- **The loop's head.** Regions: `1` the weight's place, `2` its element, `3` the basis. -/
def sOC : SState := sS [] [24] [24, 147456] [(.rax, .ptr 3 16), (.rcx, .lit 24), (.rdx, .lit 147456)] [(sA (fL 432) (s8 (s3 (.reg .rsi))), 1, 0), (sA (.reg .rbx) (s8 (s3 (.reg .rsi))), 2, 0)] [] [] [⟨0, 256, 8, .lit 16⟩]
  ((List.range 24).map fun j ↦ (tpI elW j, 766))

/-- At the loop's head again, or after it. -/
def toOC (b : Bool) : To where
  stop := .at (if b then 3779 else 3743)
  regs := [(.rbx, .reg .rbx), (.rsi, sA (.reg .rsi) (.lit 1)), (.rax, .ptr 3 16), (.rcx, .lit 24), (.rdx, .lit 147456), (.r15, .lit 16)]
  words := [(1, 0, tpS elW 3 0 24), (1, 8, tpS elW 3 1 24), (1, 16, tpS elW 3 2 24)]
  fr := [(11472, 11496)]
  hp := [(1, [(0, 24)])]
  conds := [(.cmp .eq .W64 (sA (.reg .rsi) (.lit 1)) (.lit 16), b)]

/-- At the call of `free`. -/
def toOD : To where
  stop := .call "free" 3784
  rsp := 8
  regs := [(.rdi, .reg .rbx), (.r15, .reg .r15)]

/-- **From `3784`.** Region `1` is the list. -/
def sOE : SState := sS [.got "calloc"] [] [384] [(.r15, .lit 16)] [(fL 432, 2, 0)] [] [] [] []

/-- At the call of `calloc`: word `k` of weight `q` is at `1984 + 128 k + 8 q`. -/
def toOE : To where
  stop := .call "calloc" 3957
  rsp := 8
  regs := [(.rdi, .lit 8192), (.rsi, .lit 1)]
  words := (List.range 48).map fun n ↦ (0, 2000 + 8 * n, .load 2 (24 * (n % 16) + 8 * (n / 16)) 8)
  fr := [(48, 56), (80, 88), (112, 120), (176, 184), (208, 216), (248, 256), (272, 280), (304, 312), (368, 376), (400, 408), (464, 480), (496, 504), (528, 536), (600, 608), (624, 632), (688, 696), (720, 728), (752, 760), (864, 872), (880, 888), (912, 920), (944, 952), (984, 1008), (1232, 1240), (1424, 1432), (1488, 1496), (1936, 1984), (2000, 2384)]

end

public section

theorem oaRun : ∃ lv, run code jumpTargets [] 3711 (sS [.got "malloc"] [] [] [] [] [] [] [⟨0, 49888, 8, .lit 16⟩] []) = some lv ∧ lv.all (fun lf ↦ [toOA].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem obRun : ∃ lv, run code jumpTargets [3743, 10612] 3721 (sS [] [] [] [] [] [] [] [⟨0, 1584, 8, .lit 24⟩] []) = some lv ∧ lv.all (fun lf ↦ [toOB, toON].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem obnRun : ∃ lv, run code jumpTargets [3743, 10612] 3721 (sS [] [] [] [(.rax, .lit 0)] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toOn].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem ob0Run : ∃ lv, run code jumpTargets [] 10612 (sS [] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toRef 10616 []].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem ocRun : ∃ lv, run code jumpTargets [3743, 3779] 3743 sOC = some lv ∧ lv.all (fun lf ↦ [toOC false, toOC true].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem odRun : ∃ lv, run code jumpTargets [] 3779 (sS [.got "free"] [] [] [] [] [] [] [⟨0, 49872, 8, .lit 16⟩] []) = some lv ∧ lv.all (fun lf ↦ [toOD].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem oeRun : ∃ lv, run code jumpTargets [] 3784 sOE = some lv ∧ lv.all (fun lf ↦ [toOE].any (·.ok lf)) = true := ranOk_get (by heavy_decide)

theorem call_3710 : (3710, some ProverX64V3Clmul.Field.MultilinearEqTable.entryLabel) ∈ ProverAsm.Runtime.callsIn ProverX64V3Clmul.KeccakGkr.Rows.layerCode 0 ProverX64V3Clmul.KeccakGkr.Rows.layerCode.length := by heavy_decide
theorem call_3720 : (3720, some "malloc@GOTPCREL") ∈ ProverAsm.Runtime.callsIn ProverX64V3Clmul.KeccakGkr.Rows.layerCode 0 ProverX64V3Clmul.KeccakGkr.Rows.layerCode.length := by heavy_decide
theorem call_3956 : (3956, some "calloc@GOTPCREL") ∈ ProverAsm.Runtime.callsIn ProverX64V3Clmul.KeccakGkr.Rows.layerCode 0 ProverX64V3Clmul.KeccakGkr.Rows.layerCode.length := by heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound
