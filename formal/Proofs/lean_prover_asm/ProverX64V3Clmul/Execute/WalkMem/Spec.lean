module

public import ProverX64V3Clmul.Execute.WalkMem.HeadPass
public import ProverX64V3Clmul.Execute.WalkMem.Next
public import ProverX64V3Clmul.Execute.WalkMem.Back
public import ProverX64V3Clmul.Execute.WalkMem.Disp
public import ProverX64V3Clmul.Execute.WalkMem.EndsErr

/-!
# `walk::<Mem>` meets its contract (x86-64)

`Pieces` from its proofs: the head (`head_piece`), the hint loop's body and next hint (`top_step`,
`next_step`), the dispatch (`disp_piece`), the back edge (`back_step`), and the ends `EndPieces` (the
prologue, the write-back, the error exit). `walk_spec_of_ends`: with the handlers' obligations,
`WalkMemSpec`.

The callees' contracts the loop's own code calls are hypotheses: `ExecError::new`
(`ExecErrorNewSpec`, the head's errors), `GPow::extend` (`MemExtendSpec`, the dispatch), and
`BabyBlocksPos` (`TABLE`'s blocks, which a call on the `Mem` may build, not empty).
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewSpec)

@[expose] public section

/-- **The loop's ends**: `Pieces`' `entry`, `exit` and `err`. -/
structure EndPieces [Host] (K : MemWalkKit) (rt : Runtime) (S : Nat) (k : Nat) : Prop where
  entry : ∀ σ plan prog x es stop bl tb m, WalkMemPre K rt S σ plan prog x es stop bl tb m →
    Eventually (step1 Host.exe) (fun st ↦ AtStop st ∨ ∃ (c : Ctx) (L : Nat),
      c.K = K ∧ c.rt = rt ∧ c.S = S ∧ c.m0 = m ∧ c.plan = plan ∧ c.prog = prog ∧ c.stop = stop ∧
      HeadSt k c ⟨σ, x, es, bl, tb⟩ L x.2.1.steps st) ⟨m, Host.addrOf k⟩
  exit : ∀ (c : Ctx) a L st, c.K = K → c.rt = rt → c.S = S → ExitSt k c a L st →
    Eventually (step1 Host.exe) (fun st ↦ Ret c a st ∨ AtStop st) st
  err : ∀ (c : Ctx) a L st, c.K = K → c.rt = rt → c.S = S → ErrSt k c a L st →
    Eventually (step1 Host.exe) (fun st ↦ Ret c a st ∨ AtStop st) st

/-- **The loop's own code**, from its ends. -/
theorem pieces_of_ends [Host] {K : MemWalkKit} {rt : Runtime} {S k : Nat}
    (hpl : Placed ExecuteMem.code k) (hnew : ExecErrorNewSpec rt S) (hext : MemExtendSpec rt S)
    (hbaby : BabyBlocksPos) (E : EndPieces K rt S k) : Pieces K rt S k where
  entry := E.entry
  head := head_piece hnew hbaby hpl
  top := fun _ _ _ _ _ _ _ _ _ h ↦ top_step hpl h
  next := fun _ _ _ _ _ _ _ _ _ h ↦ next_step hpl h
  disp := disp_piece hpl hext hbaby
  back := fun _ _ _ _ _ _ _ _ h ↦ back_step hpl h
  exit := E.exit
  err := E.err

/-- **`walk::<Mem>` meets its contract**, its code at `k`, given its ends, its handlers and the
contracts of `ExecError::new` and `GPow::extend`. -/
theorem walk_spec_of_ends [Host] {K : MemWalkKit} {rt : Runtime} {S k : Nat}
    (hpl : Placed ExecuteMem.code k) (hnew : ExecErrorNewSpec rt S) (hext : MemExtendSpec rt S)
    (hbaby : BabyBlocksPos) (E : EndPieces K rt S k) (hok : ∀ h, HandlerOk K rt S h) :
    WalkMemSpec K rt S :=
  walk_spec hpl (pieces_of_ends hpl hnew hext hbaby E) hok

/-- **`Pieces.entry`**: the prologue, from `WalkMemPre` to the loop's head. -/
def EntryOk [Host] (K : MemWalkKit) (rt : Runtime) (S : Nat) (k : Nat) : Prop :=
  ∀ σ plan prog x es stop bl tb m, WalkMemPre K rt S σ plan prog x es stop bl tb m →
    Eventually (step1 Host.exe) (fun st ↦ AtStop st ∨ ∃ (c : Ctx) (L : Nat),
      c.K = K ∧ c.rt = rt ∧ c.S = S ∧ c.m0 = m ∧ c.plan = plan ∧ c.prog = prog ∧ c.stop = stop ∧
      HeadSt k c ⟨σ, x, es, bl, tb⟩ L x.2.1.steps st) ⟨m, Host.addrOf k⟩

/-- **`walk::<Mem>` meets its contract**, its code at `k`, given the prologue (`EntryOk`), the
handlers (`HandlerOk`), and its callees' contracts: `ExecError::new`, `GPow::extend`,
`drop_glue::<RowSet>` (`Glue.RowSetDropSpec`), `free`; `TABLE`'s blocks not empty. -/
theorem walk_mem_spec [Host] {K : MemWalkKit} {rt : Runtime} {S k : Nat}
    (hpl : Placed ExecuteMem.code k) (hentry : EntryOk K rt S k) (hok : ∀ h, HandlerOk K rt S h)
    (hnew : ExecErrorNewSpec rt S) (hext : MemExtendSpec rt S) (hdrop : Glue.RowSetDropSpec rt S)
    (hfree : FreeSpec rt S) (hbaby : BabyBlocksPos) :
    WalkMemSpec K rt S :=
  walk_spec_of_ends hpl hnew hext hbaby ⟨hentry, exit_piece hpl hdrop, err_piece hpl hfree⟩ hok

end

#guard_axioms walk_spec_of_ends
#guard_axioms walk_mem_spec

end ProverX64V3Clmul.Execute.WalkMem
