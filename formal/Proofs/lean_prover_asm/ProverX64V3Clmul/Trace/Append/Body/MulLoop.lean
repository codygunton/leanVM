module

public import ProverX64V3Clmul.Trace.Append.Body.Loop
public meta import ProverX64V3Clmul.Trace.Append.Body.Loop

/-!
# The `MUL` table's tasks' loop in `RowSet::append` (x86-64), its code

After the `XOR` table's frees (`.LBB507_101` to `.LBB507_105`), `RowSet::append` dispatches the `MUL` table (`Tbl.mul`, the
second of `Tbl.all`). Its tasks' loop is blocks 129 to 140, from `.LBB507_105` (`.LRowSetAppend_105`), with block 141, the
resize's first (`.LBB507_114`, `mulTab.seg`'s first), at its end:

- `mulTSeg`: blocks 129 to 141, placed (`mulTSeg_placed`); `mulTSeg_labels`: its cuts are the labels `.LRowSetAppend_105`
  (0), `_108` (`Tbl.mul.iOut`, 17), `_111` (`iBody`, 35), `_112` (`iHead`, 49) and `_114` (`iEnd`, 56);
- `mul_loopCode`: its walks do what `LoopCode .mul` says, so `part_loop` applies to it.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- The `MUL` table's tasks' loop, blocks 129 to 140, and the resize's first block, 141. -/
def mulTSeg : List Directive :=
  b129 ++ (b130 ++ (b131 ++ (b132 ++ (b133 ++ (b134 ++ (b135 ++ (b136 ++ (b137 ++ (b138 ++ (b139 ++ (b140 ++ (b141))))))))))))

theorem mulTSeg_in_code : mulTSeg.IsInfixAt code b129Offset := by
  have h141 : b141.IsInfixAt code b141Offset := b141_in_code
  have h140 := isInfixAt_append_of' b140_in_code b140_next h141
  have h139 := isInfixAt_append_of' b139_in_code b139_next h140
  have h138 := isInfixAt_append_of' b138_in_code b138_next h139
  have h137 := isInfixAt_append_of' b137_in_code b137_next h138
  have h136 := isInfixAt_append_of' b136_in_code b136_next h137
  have h135 := isInfixAt_append_of' b135_in_code b135_next h136
  have h134 := isInfixAt_append_of' b134_in_code b134_next h135
  have h133 := isInfixAt_append_of' b133_in_code b133_next h134
  have h132 := isInfixAt_append_of' b132_in_code b132_next h133
  have h131 := isInfixAt_append_of' b131_in_code b131_next h132
  have h130 := isInfixAt_append_of' b130_in_code b130_next h131
  have h129 := isInfixAt_append_of' b129_in_code b129_next h130
  exact h129

/-- **The segment, placed.** -/
theorem mulTSeg_placed [Host] {K : Nat} (hp : Placed code K) : Placed mulTSeg (K + b129Offset) :=
  Placed.infix hp mulTSeg_in_code (append_ne_nil (ne_nil_of_length b129_length (by decide)))

/-- **The loop's cuts are the labels of the pinned assembly.** -/
theorem mulTSeg_labels :
    mulTSeg[0]? = some (.label ".LRowSetAppend_105") ∧
    mulTSeg[Tbl.mul.iOut]? = some (.label ".LRowSetAppend_108") ∧
    mulTSeg[Tbl.mul.iBody]? = some (.label ".LRowSetAppend_111") ∧
    mulTSeg[Tbl.mul.iHead]? = some (.label ".LRowSetAppend_112") ∧
    mulTSeg[Tbl.mul.iEnd]? = some (.label ".LRowSetAppend_114") := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rfl

end

/-! ## The walks -/

set_option Elab.async false

sym_walk mulOutW := run mulTSeg (jumpTable mulTSeg) Tbl.mul.cutsT Tbl.mul.iOut Tbl.mul.outS
sym_walk mulHeadW := run mulTSeg (jumpTable mulTSeg) Tbl.mul.cutsT Tbl.mul.iHead frameS
sym_walk mulPostW := run mulTSeg (jumpTable mulTSeg) Tbl.mul.cutsT Tbl.mul.iPost frameS
sym_walk mulBodyW := run mulTSeg (jumpTable mulTSeg) Tbl.mul.cutsT Tbl.mul.iBody Tbl.mul.bodyS

/-- Each fact of a walk's end by `rfl` or by `decide`. -/
local macro "leaf_facts" : tactic => `(tactic| ((repeat' apply And.intro) <;> first | rfl | decide))

/-- **The `MUL` table's tasks' loop** does what `LoopCode` says. -/
public theorem mul_loopCode : LoopCode .mul mulTSeg where
  out := ⟨_, _, _, mulOutW, by leaf_facts⟩
  head := ⟨_, _, mulHeadW, by leaf_facts⟩
  post := ⟨_, mulPostW, by leaf_facts⟩
  body := ⟨_, _, _, mulBodyW, by leaf_facts⟩

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mulTSeg_placed
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mulTSeg_labels
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mul_loopCode
