module

public import ProverX64V3Clmul.Trace.Append.Body.MulJob
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Trace.Append.States
public meta import ProverX64V3Clmul.Trace.Append.Body.MulJob

/-!
# The `KECCAK` table's resize and copy in `RowSet::append` (x86-64)

`kecTab`: the `KECCAK` table (`H = 160`, 176-byte rows, a chunk `2^14` rows); its segment is blocks 663 (`.LBB507_546`) to 697
(`.LBB507_577`, the job). Its code is the other tables' with its registers renamed (`kecR` to the allocation's setup, `kecC` from
the allocation loop on) and at its own directives (`kecLay`); R12 (its R15) does not hold the word at `F + 8`, which its job loads.

- its walks, each run from the `SET` table's start state renamed, say what the `SET` table's leaves say (`LeavesAs`);
- `kecRszAs`, `kecCopyAs`: so `tab_to_jobR` holds for it (`WalksAs.of_ren`);
- `kec_to_job`: from the resize's start (`RStart`) to the job (`MJobR kecLay`), or a stop.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

set_option Elab.async false

@[expose] public section

/-- The `KECCAK` table's segment, blocks 663 to 697. -/
def kecRsz : List Directive :=
  b663 ++ (b664 ++ (b665 ++ (b666 ++ (b667 ++ (b668 ++ (b669 ++ (b670 ++ (b671 ++ (b672 ++ (b673 ++ (b674 ++ (b675 ++
  (b676 ++ (b677 ++ (b678 ++ (b679 ++ (b680 ++ (b681 ++ (b682 ++ (b683 ++ (b684 ++ (b685 ++ (b686 ++ (b687 ++ (b688 ++
  (b689 ++ (b690 ++ (b691 ++ (b692 ++ (b693 ++ (b694 ++ (b695 ++ (b696 ++ (b697))))))))))))))))))))))))))))))))))

theorem kecRsz_in_code : kecRsz.IsInfixAt code b663Offset := by
  have h697 : b697.IsInfixAt code b697Offset := b697_in_code
  have h696 := isInfixAt_append_of' b696_in_code b696_next h697
  have h695 := isInfixAt_append_of' b695_in_code b695_next h696
  have h694 := isInfixAt_append_of' b694_in_code b694_next h695
  have h693 := isInfixAt_append_of' b693_in_code b693_next h694
  have h692 := isInfixAt_append_of' b692_in_code b692_next h693
  have h691 := isInfixAt_append_of' b691_in_code b691_next h692
  have h690 := isInfixAt_append_of' b690_in_code b690_next h691
  have h689 := isInfixAt_append_of' b689_in_code b689_next h690
  have h688 := isInfixAt_append_of' b688_in_code b688_next h689
  have h687 := isInfixAt_append_of' b687_in_code b687_next h688
  have h686 := isInfixAt_append_of' b686_in_code b686_next h687
  have h685 := isInfixAt_append_of' b685_in_code b685_next h686
  have h684 := isInfixAt_append_of' b684_in_code b684_next h685
  have h683 := isInfixAt_append_of' b683_in_code b683_next h684
  have h682 := isInfixAt_append_of' b682_in_code b682_next h683
  have h681 := isInfixAt_append_of' b681_in_code b681_next h682
  have h680 := isInfixAt_append_of' b680_in_code b680_next h681
  have h679 := isInfixAt_append_of' b679_in_code b679_next h680
  have h678 := isInfixAt_append_of' b678_in_code b678_next h679
  have h677 := isInfixAt_append_of' b677_in_code b677_next h678
  have h676 := isInfixAt_append_of' b676_in_code b676_next h677
  have h675 := isInfixAt_append_of' b675_in_code b675_next h676
  have h674 := isInfixAt_append_of' b674_in_code b674_next h675
  have h673 := isInfixAt_append_of' b673_in_code b673_next h674
  have h672 := isInfixAt_append_of' b672_in_code b672_next h673
  have h671 := isInfixAt_append_of' b671_in_code b671_next h672
  have h670 := isInfixAt_append_of' b670_in_code b670_next h671
  have h669 := isInfixAt_append_of' b669_in_code b669_next h670
  have h668 := isInfixAt_append_of' b668_in_code b668_next h669
  have h667 := isInfixAt_append_of' b667_in_code b667_next h668
  have h666 := isInfixAt_append_of' b666_in_code b666_next h667
  have h665 := isInfixAt_append_of' b665_in_code b665_next h666
  have h664 := isInfixAt_append_of' b664_in_code b664_next h665
  have h663 := isInfixAt_append_of' b663_in_code b663_next h664
  exact h663

/-- The `KECCAK` table: `RowSet.keccak` at 160, 176-byte rows. -/
def kecTab : Tab := ⟨160, 2883584, kecRsz, b750 ++ b751, b856, b869, ".LRowSetAppend_622", ".LRowSetAppend_548",
  ".LRowSetAppend_694", ".LRowSetAppend_701"⟩

theorem kecTab_at [Host] {K : Nat} (hp : Placed code K) :
    kecTab.At (K + b663Offset) (K + b856Offset) (K + b750Offset) (K + b869Offset) :=
  ⟨Placed.infix hp kecRsz_in_code (append_ne_nil (ne_nil_of_length b663_length (by decide))),
    Placed.infix hp b856_in_code (ne_nil_of_length b856_length (by decide)),
    Placed.infix hp (isInfixAt_append_of' b750_in_code b750_next b751_in_code)
      (append_ne_nil (ne_nil_of_length b750_length (by decide))),
    Placed.infix hp b869_in_code (ne_nil_of_length b869_length (by decide))⟩

/-- The `SET` table's registers in the `KECCAK` table's code, to the allocation's setup. -/
def kecR : RegRen where
  f | .r12 => .r15 | .r15 => .r14 | .r14 => .r12 | r => r
  g | .r15 => .r12 | .r14 => .r15 | .r12 => .r14 | r => r
  fg r := by cases r <;> rfl
  gf r := by cases r <;> rfl
  rsp := rfl

/-- The `SET` table's registers in the `KECCAK` table's code, from the allocation loop on. -/
def kecC : RegRen where
  f | .r13 => .rbx | .rbp => .r12 | .r14 => .rbp | .rbx => .r13 | .r15 => .r14 | .r12 => .r15 | r => r
  g | .rbx => .r13 | .r12 => .rbp | .rbp => .r14 | .r13 => .rbx | .r14 => .r15 | .r15 => .r12 | r => r
  fg r := by cases r <;> rfl
  gf r := by cases r <;> rfl
  rsp := rfl

theorem kecR_abi : kecR.Abi := 
  ⟨fun r h ↦ (by cases r <;> first | rfl | cases h), fun r h ↦ (by cases r <;> first | rfl | cases h)⟩
theorem kecC_abi : kecC.Abi := 
  ⟨fun r h ↦ (by cases r <;> first | rfl | cases h), fun r h ↦ (by cases r <;> first | rfl | cases h)⟩

/-- The `KECCAK` table's copy's directives. -/
def kecCuts : CopyCuts := ⟨51, 55, 109, 148, 158, 171, 186, 199⟩

/-- The `KECCAK` table's resize's layout. -/
def kecLay : RszLay := ⟨kecR, kecC, false, 18, 26, 30, kecCuts, 80⟩

/-- Its resize's cuts. -/
def kecRCuts : List Nat := [18, 26, 51, 80, 199]

end

-- The walks, from the `SET` table's start states renamed.
sym_walk kWRsz := run kecTab.seg (jumpTable kecTab.seg) kecRCuts 0 ((rszS kecTab.H).ren .id)
sym_walk kWR72 := run kecTab.seg (jumpTable kecTab.seg) kecRCuts 18 ((rsz72S kecTab.H).ren kecR)
sym_walk kWMal := run kecTab.seg (jumpTable kecTab.seg) kecRCuts 26 (malS.ren kecC)
sym_walk kWMalPost := run kecTab.seg (jumpTable kecTab.seg) kecRCuts 30 ((malPostS kecTab.H).ren kecC)
sym_walk kWRsv := run kecTab.rsv (jumpTable kecTab.rsv) [] 0 (frS.ren kecR)
sym_walk kWRsvPost := run kecTab.rsv (jumpTable kecTab.rsv) [] 7 ((rsvPostS kecTab.H).ren kecR)
sym_walk kWFail := run kecTab.fail (jumpTable kecTab.fail) [] 0 frS
sym_walk kWDst := run kecTab.seg (jumpTable kecTab.seg) kecCuts.cuts 51 (dstS.ren kecC)
sym_walk kWDstPost := run kecTab.seg (jumpTable kecTab.seg) kecCuts.cuts 55 (frS.ren kecC)
sym_walk kWV16 := run kecTab.seg (jumpTable kecTab.seg) kecCuts.cuts 109 (v16S.ren kecC)
sym_walk kWV4 := run kecTab.seg (jumpTable kecTab.seg) kecCuts.cuts 148 (v4S.ren kecC)
sym_walk kWRem := run kecTab.seg (jumpTable kecTab.seg) kecCuts.cuts 158 (frS.ren kecC)
sym_walk kWS1 := run kecTab.seg (jumpTable kecTab.seg) kecCuts.cuts 171 (s1S.ren kecC)
sym_walk kWS4 := run kecTab.seg (jumpTable kecTab.seg) kecCuts.cuts 186 (s4S.ren kecC)
sym_walk kWFail2 := run kecTab.fail2 (jumpTable kecTab.fail2) [] 0 frS

theorem WritesAs.cons [Kraken.Labels] {ρ : RegRen} {env : Env} {w w' : Write} {ws ws' : List Write} (h1 : w'.r = w.r)
    (h2 : w'.off = w.off) (h3 : w'.n = w.n) (h4 : w'.v.eval env = w.v.eval (env.ren ρ)) (h : WritesAs ρ env ws ws') :
    WritesAs ρ env (w :: ws) (w' :: ws') := ⟨h1, h2, h3, h4, h⟩

/-- `LeafAs` for a leaf of a walk here, given its conditions and registers: the other clauses by evaluation. -/
local macro "leaf_as_of " c:term ", " r:term : tactic => `(tactic| exact
  { conds := $c
    regs := $r
    mem := fun env ↦ by repeat (first | exact trivial | refine WritesAs.cons rfl rfl rfl rfl ?_)
    regions := rfl
    labels := rfl
    known := rfl
    roRegions := rfl
    stop := fun env ↦ by first | exact rfl | exact ⟨rfl, rfl⟩ })

/-- `LeafAs` for a leaf whose conditions and registers are the renamed leaf's terms. -/
local macro "leaf_as" : tactic => `(tactic| leaf_as_of (fun env h ↦ h),
  (fun env r ↦ by cases r <;> first | exact trivial | exact ⟨_, rfl, rfl⟩))

/-- `LeafAs` for a leaf some of whose sums are in another order, or with `c` false for `not c` true: its conditions and registers by
value. -/
local macro "leaf_as_ac" : tactic => `(tactic| leaf_as_of
  (fun env h ↦ by
    simp only [CondsOk, AllOf, NativeRustcX64.SBool.eval, NativeRustcX64.Sym.eval, NativeRustcX64.Sym.Env.ren, kecC, kecR, add_apply,
      Bool.not_eq_true', Bool.not_eq_false', leafAt, NativeRustcX64.Sym.Leaf.only, NativeRustcX64.Sym.Leaf.withStop,
      malPostB.L0, malPostB.L1, malPostB.L2, malPostB.L3, dstPostB.L0, dstPostB.L1, dstPostB.L2, dstPostB.L3, dstPostB.L4,
      v16B.L0, v16B.L1, v16B.L2, remB.L0, remB.L1, remB.L2, s1B.L0, s1B.L1, s1B.L2, r72LR, r72B.L0] at h ⊢
    all_goals first | with_reducible exact h | (ac_nf at h ⊢)),
  (fun env r ↦ by
    cases r <;> first
      | exact trivial
      | (refine ⟨_, rfl, ?_⟩
         simp only [NativeRustcX64.Sym.eval, NativeRustcX64.SBool.eval, NativeRustcX64.Sym.Env.ren, kecC, kecR, add_apply] <;> ac_rfl)))

@[expose] public section

/-- `malloc`'s call for the table, back at directive 30. -/
noncomputable def kecMalL : Leaf := leafAt kecLay.map (malB.L0.withReg .rdi (.lit kecTab.cb))

/-- The leaves after `malloc`, in the `KECCAK` table's order: the failure, the next chunk, `R13 + 1 = 0`, the last chunk. -/
noncomputable def kecMalPostL : List Leaf :=
  [(malPostB.L0.withStop (.out kecTab.lFail)).only [.rsp],
    (leafAt kecLay.map malPostB.L1).only [.rsp, .r14, .rbp, .rbx, .r13, .r15] true,
    (leafAt kecLay.map malPostB.L3).only [],
    (leafAt kecLay.map malPostB.L2).only [.rsp, .r14, .rbp, .r13] true]

end

section
variable [Host]

theorem kecRsz_as : WalksAs .id kecTab.seg 0 (rszS kecTab.H) (rszLR kecTab kecLay) :=
  WalksAs.of_ren kWRsz (by
    refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩ <;> leaf_as) rfl

theorem kecR72_as : WalkAs kecR kecC kecTab.seg 18 (rsz72S kecTab.H) (r72LR kecLay) :=
  WalksAs.of_ren kWR72 (by
    exact ⟨by leaf_as_ac, trivial⟩) rfl

theorem kecMal_as : WalkAs kecC kecC kecTab.seg 26 malS [kecMalL] :=
  WalksAs.of_ren kWMal (by
    exact ⟨by leaf_as, trivial⟩) rfl

theorem kecMalPost_as : WalkAs kecC kecC kecTab.seg 30 (malPostS kecTab.H) kecMalPostL :=
  WalksAs.of_ren kWMalPost (by
    refine ⟨?_, ?_, ?_, ?_, trivial⟩ <;> leaf_as_ac) rfl

theorem kecRsv_as : WalkAs kecR kecR kecTab.rsv 0 frS rsvB :=
  WalksAs.of_ren kWRsv (by
    exact ⟨by leaf_as, trivial⟩) rfl

theorem kecRsvPost_as : WalkAs kecR kecR kecTab.rsv 7 (rsvPostS kecTab.H) (rsvPostL kecTab) :=
  WalksAs.of_ren kWRsvPost (by
    exact ⟨by leaf_as, trivial⟩) rfl

/-- **The `KECCAK` table's copy's walks**, the `SET` table's renamed. -/
theorem kecCopyAs : CopyAs kecC kecTab kecCuts where
  abi := kecC_abi
  dst := WalksAs.of_ren kWDst (by exact ⟨by leaf_as, trivial⟩) rfl
  dstPost := WalksAs.of_ren kWDstPost (by refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩ <;> leaf_as_ac) rfl
  v16 := WalksAs.of_ren kWV16 (by refine ⟨?_, ?_, ?_, trivial⟩ <;> leaf_as_ac) rfl
  v4 := WalksAs.of_ren kWV4 (by refine ⟨?_, ?_, trivial⟩ <;> leaf_as) rfl
  rem := WalksAs.of_ren kWRem (by refine ⟨?_, ?_, ?_, trivial⟩ <;> leaf_as_ac) rfl
  s1 := WalksAs.of_ren kWS1 (by refine ⟨?_, ?_, ?_, trivial⟩ <;> leaf_as_ac) rfl
  s4 := WalksAs.of_ren kWS4 (by refine ⟨?_, ?_, trivial⟩ <;> leaf_as) rfl
  fail2 := ⟨_, kWFail2, rfl⟩
  lFail2 := rfl

omit [Host] in
/-- The leaves after `malloc` are of the loop's kinds (`PostLeafOk`). -/
theorem kecPostLeaves : ∀ lf ∈ kecMalPostL, PostLeafOk kecTab 26 51 lf := by
  intro lf hlf
  simp only [kecMalPostL, List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl | rfl <;>
    dsimp only [leafAt, Leaf.only, Leaf.withStop, malPostB.L0, malPostB.L1, malPostB.L2, malPostB.L3]
  · post_fail
  · post_next
  · post_dead
  · post_last

/-- **The `KECCAK` table's resize's walks**, the `SET` table's renamed. -/
theorem kecRszAs : RszAs kecTab kecLay where
  abiR := kecR_abi
  abiC := kecC_abi
  rsz := kecRsz_as
  r72 := kecR72_as
  mal := ⟨_, kecMal_as, by decide +kernel⟩
  malPost := ⟨_, kecMalPost_as, kecPostLeaves⟩
  rsv := kecRsv_as
  rsvPost := kecRsvPost_as
  lRsv := rfl
  lAlloc := rfl
  cb64 := by decide
  cbPos := by decide

/-- A chunk's failed allocation ends at a stop. -/
theorem kecFailStops {k1 : Nat} (hp : Placed kecTab.fail k1) : FailStops kecTab :=
  fun h1 h2 h3 h4 ↦ fail_stop kWFail rfl rfl hp h1 h2 h3 h4

/-- **The `KECCAK` table's resize and copy, to its job**, or a stop (`tab_to_jobR` at `kecLay`): from the resize's start
(`.LBB507_546`), the function placed at `K0`, under `malloc`'s and `do_reserve_and_handle`'s contracts. -/
theorem kec_to_job {K0 : Nat} (hcode : Placed code K0) {rt : Runtime} {S : Nat} (hmal : MallocSpec rt S)
    (hres : ReserveSpecFor coreReserveSym 24 8 true rt S) {m0 : MachineData} {K : BitVec 64 → Prop}
    {X : RCtx} (hy : RHyp S X.F K X.hb) (hx : RFacts kecTab X) (hi : RInit rt S m0 K X X.d0)
    {st : MachineState} (h : RStart (K0 + b663Offset) X st) :
    Eventually (step1 Host.exe) (fun st' ↦ MJobR kecLay (K0 + b663Offset) rt S m0 K X st' ∨ AtStop st') st :=
  have hT := kecTab_at hcode
  tab_to_jobR kecRszAs kecCopyAs hT (kecFailStops hT.fail) hmal hres hy hx hi h

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.kecRszAs
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.kecCopyAs
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.kec_to_job
