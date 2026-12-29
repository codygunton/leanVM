module

public import ProverX64V3Clmul.Trace.Append.Body.Loop
public meta import ProverX64V3Clmul.Trace.Append.Body.Loop

/-!
# The `SET` table's tasks' loop in `RowSet::append` (x86-64), its code

After the `MUL` table's frees (`.LBB507_209` to `.LBB507_213`), `RowSet::append` dispatches the `SET` table (`Tbl.set`, the
third of `Tbl.all`). Its tasks' loop starts at block 260 (`.LBB507_213`, `setSeg`'s first, `Seg.lean`):

- `setSeg_labels`: the loop's cuts are the labels `.LRowSetAppend_213` (0), `_216` (`Tbl.set.iOut`, 17), `_218` (`iBody`, 33),
  `_219` (`iHead`, 47) and `_222` (`iEnd`, 55);
- `set_loopCode`: its walks, run from the `SET` table's own code, do what `LoopCode .set` says, so `part_loop` applies to it.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- **The loop's cuts are the labels of the pinned assembly.** -/
theorem setSeg_labels :
    setSeg[0]? = some (.label ".LRowSetAppend_213") ∧
    setSeg[Tbl.set.iOut]? = some (.label ".LRowSetAppend_216") ∧
    setSeg[Tbl.set.iBody]? = some (.label ".LRowSetAppend_218") ∧
    setSeg[Tbl.set.iHead]? = some (.label ".LRowSetAppend_219") ∧
    setSeg[Tbl.set.iEnd]? = some (.label ".LRowSetAppend_222") := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rfl

end

/-! ## The walks -/

set_option Elab.async false

sym_walk setOutW := run setSeg (jumpTable setSeg) Tbl.set.cutsT Tbl.set.iOut Tbl.set.outS
sym_walk setHeadW := run setSeg (jumpTable setSeg) Tbl.set.cutsT Tbl.set.iHead frameS
sym_walk setPostW := run setSeg (jumpTable setSeg) Tbl.set.cutsT Tbl.set.iPost frameS
sym_walk setBodyW := run setSeg (jumpTable setSeg) Tbl.set.cutsT Tbl.set.iBody Tbl.set.bodyS

/-- Each fact of a walk's end by `rfl` or by `decide`. -/
local macro "leaf_facts" : tactic => `(tactic| ((repeat' apply And.intro) <;> first | rfl | decide))

/-- **The `SET` table's tasks' loop** does what `LoopCode` says. -/
public theorem set_loopCode : LoopCode .set setSeg where
  out := ⟨_, _, _, setOutW, by leaf_facts⟩
  head := ⟨_, _, setHeadW, by leaf_facts⟩
  post := ⟨_, setPostW, by leaf_facts⟩
  body := ⟨_, _, _, setBodyW, by leaf_facts⟩

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.setSeg_labels
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.set_loopCode
