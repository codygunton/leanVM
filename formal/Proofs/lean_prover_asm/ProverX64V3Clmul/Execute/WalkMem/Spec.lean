module

public import ProverX64V3Clmul.Execute.WalkMem.HeadPass
public import ProverX64V3Clmul.Execute.WalkMem.Next
public import ProverX64V3Clmul.Execute.WalkMem.Back
public import ProverX64V3Clmul.Execute.WalkMem.Disp
public import ProverX64V3Clmul.Execute.WalkMem.EndsErr
public import ProverX64V3Clmul.Execute.WalkMem.Entry
public import ProverX64V3Clmul.Execute.WalkMem.ContractIn

/-!
# `walk::<Mem>` meets its contract (x86-64)

`Pieces` from its proofs: the prologue (`entry_piece`), the head (`head_piece`), the hint loop's body and next hint (`top_step`,
`next_step`), the dispatch (`disp_piece`), the back edge (`back_step`), and the ends `EndPieces` (the
prologue, the write-back, the error exit). `walk_spec_of_ends`: with the handlers' obligations,
`WalkMemRetSpecIn`.

The callees' contracts the loop's own code calls are hypotheses: `ExecError::new`
(`ExecErrorNewAllocSpec`, the head's errors), `GPow::extend` (`MemExtendSpec`, the dispatch), and
`BabyBlocksPos` (`TABLE`'s blocks, which a call on the `Mem` may build, not empty).
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec)

@[expose] public section

/-- **The loop's ends**: `Pieces`' `entry`, `exit` and `err`, for each `W`. -/
structure EndPieces [Host] (W : Prop) (K : MemWalkKit) (rt : Runtime) (S : Nat) (k : Nat) : Prop where
  entry : ∀ σ plan prog x es stop bl tb m, WalkIn stop x → WalkMemPre K rt S σ plan prog x es stop bl tb m →
    Eventually (step1 Host.exe) (fun st ↦ ProverX64V3Clmul.Runtime.AllocAbort st ∨ ∃ (c : Ctx) (L : Nat),
      c.K = K ∧ c.rt = rt ∧ c.S = S ∧ c.m0 = m ∧ c.plan = plan ∧ c.prog = prog ∧ c.stop = stop ∧
      HeadSt k c ⟨σ, x, es, bl, tb⟩ L x.2.1.steps st) ⟨m, Host.addrOf k⟩
  exit : ∀ (c : Ctx) a L st, c.K = K → c.rt = rt → c.S = S → ExitSt k c a L st →
    Eventually (step1 Host.exe) (fun st ↦ Ret c a st ∨ WStop W c a st) st
  err : ∀ (c : Ctx) a L st, c.K = K → c.rt = rt → c.S = S → ErrSt k c a L st →
    Eventually (step1 Host.exe) (fun st ↦ Ret c a st ∨ WStop W c a st) st

/-- **The loop's own code**, from its ends. -/
theorem pieces_of_ends [Host] {K : MemWalkKit} {rt : Runtime} {S k : Nat}
    (hpl : Placed ExecuteMem.code k) (hnew : ExecErrorNewAllocSpec rt S) (hext : MemExtendSpec rt S)
    (hbaby : BabyBlocksPos) (E : EndPieces (Wide K rt S) K rt S k) : Pieces (Wide K rt S) K rt S k where
  entry := E.entry
  head := fun c a L n st hK hrt hS h ↦ by
    subst hK hrt hS
    exact head_piece hnew hbaby hpl c a L n st rfl rfl rfl h
  top := fun _ _ _ _ _ _ _ _ _ h ↦ (top_step hpl h).mono fun _ ↦ .inl
  next := fun _ _ _ _ _ _ _ _ _ h ↦ next_step hpl h
  disp := disp_piece hpl hext hbaby
  back := fun _ _ _ _ _ _ _ _ h ↦ back_step hpl h
  exit := E.exit
  err := E.err

/-- **`walk::<Mem>` meets its contract**, its code at `k`, given its ends, its handlers and the
contracts of `ExecError::new` and `GPow::extend`. -/
theorem walk_spec_of_ends [Host] {K : MemWalkKit} {rt : Runtime} {S k : Nat}
    (hpl : Placed ExecuteMem.code k) (hnew : ExecErrorNewAllocSpec rt S) (hext : MemExtendSpec rt S)
    (hbaby : BabyBlocksPos) (E : EndPieces (Wide K rt S) K rt S k) (hok : ∀ h, HandlerOk K rt S h) :
    WalkMemRetSpecIn K rt S :=
  walk_spec hpl (pieces_of_ends hpl hnew hext hbaby E) hok

/-- **`walk::<Mem>` meets its contract**, its code at `k`, given the handlers (`HandlerOk`) and its
callees' contracts: `ExecError::new`, `GPow::extend`, `drop_glue::<RowSet>`
(`DropGlue.RowSetDropSpec`), `free`; `TABLE`'s blocks not empty. The prologue is `entry_piece`. -/
theorem walk_mem_spec [Host] {K : MemWalkKit} {rt : Runtime} {S k : Nat}
    (hpl : Placed ExecuteMem.code k) (hok : ∀ h, HandlerOk K rt S h)
    (hnew : ExecErrorNewAllocSpec rt S) (hext : MemExtendSpec rt S) (hdrop : ProverX64V3Clmul.DropGlue.RowSetDropSpec rt S)
    (hfree : FreeSpec rt S) (hbaby : BabyBlocksPos) :
    WalkMemRetSpecIn K rt S :=
  walk_spec_of_ends hpl hnew hext hbaby
    ⟨entry_piece hpl hbaby, exit_piece hpl hdrop, err_piece hpl hfree⟩ hok

end

#guard_axioms walk_spec_of_ends
#guard_axioms walk_mem_spec

end ProverX64V3Clmul.Execute.WalkMem
