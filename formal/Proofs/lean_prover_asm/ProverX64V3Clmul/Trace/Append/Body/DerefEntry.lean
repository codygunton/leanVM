module

public import ProverX64V3Clmul.Runtime.StopIn
public import Bridge.ProverAsm.Statement.Prove
public import ProverX64V3Clmul.Trace.Append.Body.TabEntry
public meta import ProverX64V3Clmul.Trace.Append.Body.TabEntry

/-!
# The `DEREF` table's entry and tasks' loop in `RowSet::append` (x86-64)

After the `SET` table's frees (`.LBB507_317` to `.LBB507_321`), `RowSet::append` dispatches the `DEREF` table (`Tbl.deref`, the
fourth of `Tbl.all`). Its entry and tasks' loop are blocks 391 to 401, with block 402, the resize's first (`.LBB507_330`,
`derefTab.seg`'s first), at the loop's end. The code is the `SET` table's but for the `RowSet`'s words (`H = 96`).

- `derefTSeg`: blocks 391 to 402, placed (`derefTSeg_placed`); `derefTSeg_labels`: its cuts;
- `deref_entCode`, `deref_loopCode`: its own walks do what `EntCode` and `LoopCode` say;
- `deref_next_start`, `deref_next_tasks`: `tab_start_of` and `tab_tasks_at` for it, from `NextAt .set .deref`.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open ProverX64V3Clmul.Runtime (AllocEnds ReserveStopFor GrowOneStopFor)
open ProverAsm.Statement (AtAllocFailure)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- The `DEREF` table's entry and tasks' loop, blocks 391 to 401, and the resize's first block, 402. -/
def derefTSeg : List Directive :=
  b391 ++ (b392 ++ (b393 ++ (b394 ++ (b395 ++ (b396 ++ (b397 ++ (b398 ++ (b399 ++ (b400 ++ (b401 ++ (b402)))))))))))

theorem derefTSeg_in_code : derefTSeg.IsInfixAt code b391Offset := by
  have h402 : b402.IsInfixAt code b402Offset := b402_in_code
  have h401 := isInfixAt_append_of' b401_in_code b401_next h402
  have h400 := isInfixAt_append_of' b400_in_code b400_next h401
  have h399 := isInfixAt_append_of' b399_in_code b399_next h400
  have h398 := isInfixAt_append_of' b398_in_code b398_next h399
  have h397 := isInfixAt_append_of' b397_in_code b397_next h398
  have h396 := isInfixAt_append_of' b396_in_code b396_next h397
  have h395 := isInfixAt_append_of' b395_in_code b395_next h396
  have h394 := isInfixAt_append_of' b394_in_code b394_next h395
  have h393 := isInfixAt_append_of' b393_in_code b393_next h394
  have h392 := isInfixAt_append_of' b392_in_code b392_next h393
  have h391 := isInfixAt_append_of' b391_in_code b391_next h392
  exact h391

/-- **The segment, placed.** -/
theorem derefTSeg_placed [Host] {K : Nat} (hp : Placed code K) : Placed derefTSeg (K + b391Offset) :=
  Placed.infix hp derefTSeg_in_code (append_ne_nil (ne_nil_of_length b391_length (by decide)))

/-- **The loop's cuts are the labels of the pinned assembly.** -/
theorem derefTSeg_labels :
    derefTSeg[0]? = some (.label ".LRowSetAppend_321") ∧
    derefTSeg[Tbl.deref.iOut]? = some (.label ".LRowSetAppend_324") ∧
    derefTSeg[Tbl.deref.iBody]? = some (.label ".LRowSetAppend_326") ∧
    derefTSeg[Tbl.deref.iHead]? = some (.label ".LRowSetAppend_327") ∧
    derefTSeg[Tbl.deref.iEnd]? = some (.label ".LRowSetAppend_330") := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rfl

end

/-! ## The walks -/

set_option Elab.async false

sym_walk wEntDeref := run derefTSeg (jumpTable derefTSeg) Tbl.deref.cutsT 0 (entS .deref)
sym_walk derefOutW := run derefTSeg (jumpTable derefTSeg) Tbl.deref.cutsT Tbl.deref.iOut Tbl.deref.outS
sym_walk derefHeadW := run derefTSeg (jumpTable derefTSeg) Tbl.deref.cutsT Tbl.deref.iHead frameS
sym_walk derefPostW := run derefTSeg (jumpTable derefTSeg) Tbl.deref.cutsT Tbl.deref.iPost frameS
sym_walk derefBodyW := run derefTSeg (jumpTable derefTSeg) Tbl.deref.cutsT Tbl.deref.iBody Tbl.deref.bodyS

/-- Each fact of a walk's end by `rfl` or by `decide`. -/
local macro "leaf_facts" : tactic => `(tactic| ((repeat' apply And.intro) <;> first | rfl | decide))

public section

/-- **The `DEREF` table's entry** (`.LBB507_321`), by its own walk. -/
theorem deref_entCode : EntCode .deref derefTSeg := ⟨⟨_, _, wEntDeref, by leaf_facts⟩⟩

/-- **The `DEREF` table's tasks' loop** does what `LoopCode` says. -/
theorem deref_loopCode : LoopCode .deref derefTSeg where
  out := ⟨_, _, _, derefOutW, by leaf_facts⟩
  head := ⟨_, _, derefHeadW, by leaf_facts⟩
  post := ⟨_, derefPostW, by leaf_facts⟩
  body := ⟨_, _, _, derefBodyW, by leaf_facts⟩

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {K0 : Nat} {m : MachineData}

/-- **The `DEREF` table's tasks' loop's start** (x86-64): from `.LBB507_321` after the `SET` table's dispatch and frees
(`NextAt .set .deref`), by either path: `tab_start_of`. No contract is called. -/
theorem deref_next_start (hcode : Placed code K0) (h : AppendCallSite rt S Sw Sd C m) {st : MachineState} {σF : RtState}
    {l : Nat → BitVec 64 × Nat} (hs : NextAt .set .deref (K0 + b391Offset) rt S C m σF l st) :
    Eventually (step1 Host.exe) (TabStartAt .deref (K0 + b391Offset) rt S C m st.data σF l) st :=
  tab_start_of h (by decide) (derefTSeg_placed hcode) deref_entCode rfl hs

/-- **From the `DEREF` table's entry to its tasks' end** (x86-64): `deref_next_start`, then `tab_tasks_at` under `grow_one`'s
contract: the tasks' end `.LBB507_330` (`TabEndAt`, from the machine `st.data` at the entry), or a stop. -/
theorem deref_next_tasks {Stp : MachineState → Prop} [AllocEnds Stp] (hcode : Placed code K0) (hgrow : GrowOneStopFor Stp eventGrowOneSym 32 8 rt S)
    (h : AppendCallSite rt S Sw Sd C m) {st : MachineState} {σF : RtState} {l : Nat → BitVec 64 × Nat}
    (hs : NextAt .set .deref (K0 + b391Offset) rt S C m σF l st) :
    Eventually (step1 Host.exe) (fun st' ↦ TabEndAt .deref (K0 + b391Offset) rt S C m st.data σF l st' ∨ Stp st') st :=
  (deref_next_start hcode h hs).bind fun _ h1 ↦ tab_tasks_at (Stp := Stp) (derefTSeg_placed hcode) deref_loopCode hgrow h1

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.derefTSeg_labels
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.deref_entCode
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.deref_loopCode
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.deref_next_start
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.deref_next_tasks
