module

public import ProverX64V3Clmul.Runtime.StopIn
public import Bridge.ProverAsm.Statement.Prove
public import ProverX64V3Clmul.Trace.Append.Body.TabEntry
public meta import ProverX64V3Clmul.Trace.Append.Body.TabEntry

/-!
# The `KECCAK` table's entry and tasks' loop in `RowSet::append` (x86-64)

After the `JUMP` table's frees (`.LBB507_533` to `.LBB507_537`), `RowSet::append` dispatches the `KECCAK` table (`Tbl.kec`, the
last of `Tbl.all`). Its entry and tasks' loop are blocks 651 to 662, with block 663, the resize's first (`.LBB507_546`),
at the loop's end. The code is the other tables' but for the `RowSet`'s words (`H = 160`), the loop's registers and the frame's
word of the part's entry (`F + 88`), which `Tbl` gives.

- `kecTSeg`: blocks 651 to 663, placed (`kecTSeg_placed`); `kecTSeg_labels`: its cuts;
- `kec_entCode`, `kec_loopCode`: its own walks do what `EntCode` and `LoopCode` say;
- `kec_next_start`, `kec_next_tasks`: `tab_start_of` and `tab_tasks_at` for it, from `NextAt .jump .kec`.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open ProverX64V3Clmul.Runtime (AllocEnds ReserveStopFor GrowOneStopFor)
open ProverAsm.Statement (AtAllocFailure)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- The `KECCAK` table's entry and tasks' loop, blocks 651 to 662, and the resize's first block, 663. -/
def kecTSeg : List Directive :=
  b651 ++ (b652 ++ (b653 ++ (b654 ++ (b655 ++ (b656 ++ (b657 ++ (b658 ++ (b659 ++ (b660 ++ (b661 ++ (b662 ++ b663)))))))))))

theorem kecTSeg_in_code : kecTSeg.IsInfixAt code b651Offset := by
  have h663 : b663.IsInfixAt code b663Offset := b663_in_code
  have h662 := isInfixAt_append_of' b662_in_code b662_next h663
  have h661 := isInfixAt_append_of' b661_in_code b661_next h662
  have h660 := isInfixAt_append_of' b660_in_code b660_next h661
  have h659 := isInfixAt_append_of' b659_in_code b659_next h660
  have h658 := isInfixAt_append_of' b658_in_code b658_next h659
  have h657 := isInfixAt_append_of' b657_in_code b657_next h658
  have h656 := isInfixAt_append_of' b656_in_code b656_next h657
  have h655 := isInfixAt_append_of' b655_in_code b655_next h656
  have h654 := isInfixAt_append_of' b654_in_code b654_next h655
  have h653 := isInfixAt_append_of' b653_in_code b653_next h654
  have h652 := isInfixAt_append_of' b652_in_code b652_next h653
  have h651 := isInfixAt_append_of' b651_in_code b651_next h652
  exact h651

/-- **The segment, placed.** -/
theorem kecTSeg_placed [Host] {K : Nat} (hp : Placed code K) : Placed kecTSeg (K + b651Offset) :=
  Placed.infix hp kecTSeg_in_code (append_ne_nil (ne_nil_of_length b651_length (by decide)))

/-- **The loop's cuts are the labels of the pinned assembly.** -/
theorem kecTSeg_labels :
    kecTSeg[0]? = some (.label ".LRowSetAppend_537") ∧
    kecTSeg[Tbl.kec.iOut]? = some (.label ".LRowSetAppend_540") ∧
    kecTSeg[Tbl.kec.iBody]? = some (.label ".LRowSetAppend_543") ∧
    kecTSeg[Tbl.kec.iHead]? = some (.label ".LRowSetAppend_544") ∧
    kecTSeg[Tbl.kec.iEnd]? = some (.label ".LRowSetAppend_546") := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rfl

end

/-! ## The walks -/

set_option Elab.async false

sym_walk wEntKec := run kecTSeg (jumpTable kecTSeg) Tbl.kec.cutsT 0 (entS .kec)
sym_walk kecOutW := run kecTSeg (jumpTable kecTSeg) Tbl.kec.cutsT Tbl.kec.iOut Tbl.kec.outS
sym_walk kecHeadW := run kecTSeg (jumpTable kecTSeg) Tbl.kec.cutsT Tbl.kec.iHead frameS
sym_walk kecPostW := run kecTSeg (jumpTable kecTSeg) Tbl.kec.cutsT Tbl.kec.iPost frameS
sym_walk kecBodyW := run kecTSeg (jumpTable kecTSeg) Tbl.kec.cutsT Tbl.kec.iBody Tbl.kec.bodyS

/-- Each fact of a walk's end by `rfl` or by `decide`. -/
local macro "leaf_facts" : tactic => `(tactic| ((repeat' apply And.intro) <;> first | rfl | decide))

public section

/-- **The `KECCAK` table's entry** (`.LBB507_537`), by its own walk. -/
theorem kec_entCode : EntCode .kec kecTSeg := ⟨⟨_, _, wEntKec, by leaf_facts⟩⟩

/-- **The `KECCAK` table's tasks' loop** does what `LoopCode` says. -/
theorem kec_loopCode : LoopCode .kec kecTSeg where
  out := ⟨_, _, _, kecOutW, by leaf_facts⟩
  head := ⟨_, _, kecHeadW, by leaf_facts⟩
  post := ⟨_, kecPostW, by leaf_facts⟩
  body := ⟨_, _, _, kecBodyW, by leaf_facts⟩

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {K0 : Nat} {m : MachineData}

/-- **The `KECCAK` table's tasks' loop's start** (x86-64): from `.LBB507_537` after the `JUMP` table's dispatch and frees
(`NextAt .jump .kec`), by either path: `tab_start_of`. No contract is called. -/
theorem kec_next_start (hcode : Placed code K0) (h : AppendCallSite rt S Sw Sd C m) {st : MachineState} {σF : RtState}
    {l : Nat → BitVec 64 × Nat} (hs : NextAt .jump .kec (K0 + b651Offset) rt S C m σF l st) :
    Eventually (step1 Host.exe) (TabStartAt .kec (K0 + b651Offset) rt S C m st.data σF l) st :=
  tab_start_of h (by decide) (kecTSeg_placed hcode) kec_entCode rfl hs

/-- **From the `KECCAK` table's entry to its tasks' end** (x86-64): `kec_next_start`, then `tab_tasks_at` under `grow_one`'s
contract: the tasks' end `.LBB507_546` (`TabEndAt`, from the machine `st.data` at the entry), or a stop. -/
theorem kec_next_tasks {Stp : MachineState → Prop} [AllocEnds Stp] (hcode : Placed code K0) (hgrow : GrowOneStopFor Stp eventGrowOneSym 32 8 rt S)
    (h : AppendCallSite rt S Sw Sd C m) {st : MachineState} {σF : RtState} {l : Nat → BitVec 64 × Nat}
    (hs : NextAt .jump .kec (K0 + b651Offset) rt S C m σF l st) :
    Eventually (step1 Host.exe) (fun st' ↦ TabEndAt .kec (K0 + b651Offset) rt S C m st.data σF l st' ∨ Stp st') st :=
  (kec_next_start hcode h hs).bind fun _ h1 ↦ tab_tasks_at (Stp := Stp) (kecTSeg_placed hcode) kec_loopCode hgrow h1

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.kecTSeg_labels
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.kec_entCode
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.kec_loopCode
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.kec_next_start
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.kec_next_tasks
