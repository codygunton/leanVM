module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.Kit
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.Kit
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Read
public import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.Contract
import ProverAsm.Heavy

/-!
# The coefficient where the coordinate is zero, the walks (x86-64)

From `6546`, where the round's coordinate is zero and the value at `1` must come from the table, to `.L596` (`6702`):

- `zaRun`, `zbRun`, `zcRun`: the sums' buffer is cleared (`memset`), the weights of the rest of the point are made (`eq_table`), the loop over them starts at `.L576` (`6573`);
- `zdRun`, `zeRun`: a turn: the weight goes to the frame, a division gives the segment of the row, the row's slice goes to the call of `Round::add`;
- `zgRun`, `zhRun`: the turn's end, and the weights' block is freed;
- `ziRun`: `PolyEval`'s `72` lookups, all of them in one walk, and the coefficient.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ToRound
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd (roundAddLabel)

set_option Elab.async false

@[expose] public section

/-- The registers that a walk keeps. -/
abbrev sameR (l : List Reg64) : List (Reg64 × Sym) := l.map fun r ↦ (r, .reg r)

/-- At the call of `memset`. -/
def toZA : To where
  stop := .call "memset" 6555
  rsp := 8
  regs := [(.rdi, .ptr 0 11472), (.rsi, .lit 0), (.rdx, .lit 576), (.rbx, .bin .sub .W64 (fL 152) (.reg .r14)), (.r15, .bin .add .W64 (fL 560) (.bin .mul .W64 (fL 96) (.lit 8)))]

/-- At the call of `eq_table`. -/
def toZB : To where
  stop := .call Field.MultilinearEqTable.entryLabel 6559
  rsp := 8
  regs := [(.rdi, .ptr 0 3024), (.rsi, .reg .r15), (.rdx, .reg .rbx)]

/-- A word is zero, as `test` has it. -/
abbrev tzC (o : Nat) : SBool := .cmp .eq .W64 (.bin .and .W64 (fL o) (fL o)) (.lit 0)

/-- At the loop's head, and where there is no weight or no pair of rows. -/
def toZC : List To := [{ stop := .at 6643, conds := [(tzC 3024, true)] }, { stop := .at 10509, conds := [(tzC 32, true)] },
  { stop := .at 6573
    regs := [(.rbx, .lit 0), (.r12, .lit 0), (.r14, .lit 0), (.rcx, fL 32), (.r15, fL 3016), (.r13, .bin .add .W64 (.bin .shl .W64 (fL 3024) (.lit 3)) (.bin .mul .W64 (.bin .shl .W64 (fL 3024) (.lit 3)) (.lit 2)))] }]

/-- At the division, of 64 bits or of 32. -/
def toZD (b : Bool) : To where
  stop := .at (if b then 6605 else 6584)
  regs := (.rax, if b then .un .trunc .W32 (.reg .rbx) else .reg .rbx) :: (.rdx, .lit 0) :: sameR [.rbx, .rcx, .r12, .r13, .r14, .r15]
  words := [(0, 5328, .load 1 0 8), (0, 5336, .load 1 8 8), (0, 5344, .load 1 16 8)]
  fr := [(5328, 5352)]
  conds := [(.cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 (.reg .rbx) (.reg .rcx)) (.lit 32)) (.lit 0), b)]

/-- The odd row of the pair, and where it is: of the table, or of the padding rows. -/
abbrev zRow : Sym := .bin .add .W64 (.bin .mul .W64 (.reg .r14) (.lit 2)) (.lit 1)
abbrev zOffL : Sym := .bin .mul .W64 (.bin .add .W64 (.bin .mul .W64 (.reg .rax) (fL 288)) zRow) (.lit 4800)
abbrev zOffP : Sym := .bin .mul .W64 (.reg .rax) (.lit 4800)
abbrev zAt (b : Nat) (o : Sym) : Sym := .bin .add .W64 (fL b) (.bin .mul .W64 o (.lit 8))

/-- At the call of `Round::add`, with the row at `v` four times. -/
def toZE (v : Sym) (c : SBool × Bool) : To where
  stop := .call roundAddLabel 6633
  rsp := 8
  regs := [(.rdi, .ptr 0 1152), (.rsi, .ptr 0 11472), (.rdx, .ptr 0 49872), (.rcx, .ptr 0 5328)] ++ sameR [.rbx, .r12, .r13, .r14, .r15]
  words := [(0, 49872, v), (0, 49880, .lit 4800), (0, 49888, v), (0, 49896, .lit 4800), (0, 49904, v), (0, 49912, .lit 4800), (0, 49920, v), (0, 49928, .lit 4800)]
  fr := [(49872, 49936)]
  conds := [c]

/-- The row is one of the table's. -/
abbrev zLive : SBool := .cmp .ult .W64 zRow (fL 288)

/-- The row is the table's (`l`), as the code after a division of 64 bits (`false`) or of 32 (`true`) tests it. -/
def zTest (b l : Bool) : SBool × Bool := if b then (zLive, l) else (.not zLive, !l)

/-- The places after the test of the row. -/
def toZEs (b : Bool) : List To := [toZE (zAt 848 zOffL) (zTest b true), toZE (zAt 64 zOffP) (zTest b false),
  { stop := .at 8154, conds := [(.cmp .ult .W64 (fL 160) zOffP, true)] },
  { stop := .at 8164, conds := [(.or (.cmp .ult .W64 (.bin .sub .W64 (fL 160) zOffP) (.lit 4799)) (.cmp .eq .W64 (.bin .sub .W64 (fL 160) zOffP) (.lit 4799)), true), (.cmp .ult .W64 (fL 160) zOffP, false)] },
  { stop := .at 8159, conds := [zTest b true, (.cmp .ult .W64 (fL 656) zOffL, true)] },
  { stop := .at 8169, conds := [zTest b true, (.cmp .ult .W64 (.bin .sub .W64 (fL 656) zOffL) (.lit 4800), true), (.cmp .ult .W64 (fL 656) zOffL, false)] }]

/-- After the call, the next turn or the end. -/
def toZG (b : Bool) : To where
  stop := .at (if b then 6573 else 6643)
  regs := [(.rbx, .bin .add .W64 (.reg .rbx) (.lit 1)), (.rcx, fL 32), (.r12, .bin .add .W64 (.lit 24) (.reg .r12)),
    (.r14, .ite (.not (.cmp .eq .W64 (.bin .add .W64 (.reg .r14) (.lit 1)) (fL 32))) (.bin .add .W64 (.reg .r14) (.lit 1)) (.lit 0))] ++ sameR [.r13, .r15]
  conds := [(.not (.cmp .eq .W64 (.reg .r13) (.bin .add .W64 (.lit 24) (.reg .r12))), b)]

/-- At the call of `free`, or past it where nothing was allocated. -/
def toZH : List To := [{ stop := .at 6649, conds := [(.cmp .eq .W64 (fL 3008) (.lit 0), true)] }, { stop := .call "free" 6649, rsp := 8, regs := [(.rdi, .reg .r15)] }]

/-- Byte `j` of the words `w`, as the code reads it; three times it, the index in the table. -/
def zZ (w : Nat → Sym) (j : Nat) : Sym := .un (.zext .W8) .W32 (.bin .shr .W64 (w (j / 8)) (.lit (256 * (j / 32) + 8 * (j % 8))))
def zI (w : Nat → Sym) (j : Nat) : Sym := .bin .add .W64 (zZ w j) (.bin .mul .W64 (zZ w j) (.lit 2))
/-- Limb `t` of table `j`'s entry, the tables in region `q`, and the sum of the first `n`. -/
def zL (q : Nat) (w : Nat → Sym) (t j : Nat) : Sym := .loadx q (6144 * j + 8 * t) (.bin .mul .W64 (zI w j) (.lit 8)) 8
def zS (q : Nat) (w : Nat → Sym) (t : Nat) : Nat → Sym
  | 0 => .lit 0
  | j + 1 => .bin .xor .W64 (zS q w t j) (zL q w t j)
/-- The words at `o` of region `0`. -/
def zW (o t : Nat) : Sym := .load 0 (o + 8 * t) 8

/-- At `6702`, with the coefficient at `1336`. -/
def toZI : To where
  stop := .at 6702
  regs := [(.r12, .ptr 0 1696), (.r13, fL 416), (.r14, .bin .add .W64 (fL 384) (.lit 1)), (.r15, fL 560)]
  words := [(0, 1352, .bin .xor .W64 (.bin .xor .W64 (fL 192) (zS 1 (zW 11472) 0 72)) (fL 256)), (0, 1360, .bin .xor .W64 (.bin .xor .W64 (fL 200) (zS 1 (zW 11472) 1 72)) (fL 264)),
    (0, 1368, .bin .xor .W64 (.bin .xor .W64 (fL 512) (zS 1 (zW 11472) 2 72)) (fL 352))]
  fr := [(1352, 1376)]

/-- The start of that walk. -/
def ziS : SState := sS [] [] [442368] [] [] [] [] [⟨0, 1168, 8, .lit 72⟩, ⟨0, 1160, 8, .ptr 1 0⟩] ((List.range 72).map fun j ↦ (zI (zW 11472) j, 766))

end

public section

theorem zaRun : ∃ lv, run code jumpTargets [] 6546 (sS [.got "memset"] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toZA].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem zbRun : ∃ lv, run code jumpTargets [] 6555 (sS [] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toZB].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem zcRun : ∃ lv, run code jumpTargets [6573, 6643, 10509] 6559 (sS [] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ toZC.any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem zdRun : ∃ lv, run code jumpTargets [6584, 6605] 6573 (sS [] [] [24] [] [(.bin .add .W64 (.reg .r15) (.reg .r12), 1, 0)] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toZD true, toZD false].any (·.ok lf)) = true :=
  ranOk_get (by heavy_decide)
/-- From the quotient to the call, past a division of 64 bits or of 32 (`b`). -/
theorem zeRun (b : Bool) : ∃ lv, run code jumpTargets [8154, 8159, 8164, 8169] (if b then 6606 else 6585) (sS [] [] [] [(.rdx, .reg .r14)] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ (toZEs b).any (·.ok lf)) = true :=
  by cases b <;> exact ranOk_get (by heavy_decide)
theorem zgRun : ∃ lv, run code jumpTargets [6573, 6643] 6633 (sS [] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toZG true, toZG false].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem zhRun : ∃ lv, run code jumpTargets [6649] 6643 (sS [.got "free"] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ toZH.any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem ziRun : ∃ lv, run code jumpTargets [6694, 6702] 6649 ziS = some lv ∧ lv.all (fun lf ↦ [toZI].any (·.ok lf)) = true := ranOk_get (by heavy_decide)

end

#guard_axioms ziRun

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
