module

public import ProverX64V3Clmul.Runtime.StopIn
public import Bridge.ProverAsm.Statement.Prove
public import ProverX64V3Clmul.Trace.Append.Body.DrowNext
public import ProverX64V3Clmul.Trace.Append.Body.DerefPool
public import ProverX64V3Clmul.Trace.Append.Body.JumpPool

/-!
# A table of 24-byte rows, from its entry to the next table's (x86-64)

`DrowPool.Ok.next`: for a table `D` whose dispatch and pooled path are `DrowPool.Ok`, from its entry (`NextAt tb D.t`) by its inline
path or its pooled one to the next table's entry (`NextAt D.t nx`), or a stop. `deref_next` and `jump_next` are the `DEREF` and
`JUMP` tables', the last before `KECCAK`'s.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open ProverX64V3Clmul.Runtime (AllocEnds ReserveStopFor GrowOneStopFor)
open ProverAsm.Statement (AtAllocFailure)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {K0 KT : Nat}

/-- **A table's dispatch, from its entry to the next table's** (x86-64), on its inline path or the pooled one: from `NextAt tb D.t`,
for a call with `AppendCallSite`, the pinned code placed at `K0` and the 24-byte rows' trampoline at `KT`, under the pool's and the
allocator's contracts, to `NextAt D.t nx` for the frees' last runtime and the workers' lines there; or a stop. -/
theorem DrowPool.Ok.next {Stp : MachineState → Prop} [AllocEnds Stp] {D : DrowTab} {P : DrowPool D} (hX : P.Ok) (hd : ClaimDrains rt Sd C.cell C.off)
    (h : AppendCallSite rt S Sw Sd C m) (hfree : FreeSpec rt S) (hgrow : GrowOneStopFor Stp eventGrowOneSym 32 8 rt S)
    (hmal : MallocSpec rt S) (hres : ReserveStopFor Stp coreReserveSym 24 8 rt S) (hcode : Placed code K0)
    (hpT : Placed ProverX64V3Clmul.Execute.TraceRowsClosure0.code KT) (h56 : 56 ≤ Sd) (hbud : rt.budget ≤ Sd + drainFrame)
    {tb nx : Tbl} (htb : D.t.idx = tb.idx + 1) (hnx : D.t.idx < nx.idx) {st : MachineState} {σF : RtState}
    {l : Nat → BitVec 64 × Nat} (hs : NextAt tb D.t (K0 + D.oT) rt S C m σF l st) :
    Eventually (step1 Host.exe) (fun s ↦ Stp s ∨ ∃ (σF' : RtState) (l' : Nat → BitVec 64 × Nat),
      NextAt D.t nx (K0 + D.oN) rt S C m σF' l' s) st := by
  have hfr : 2 ≤ C.T → LockFree C st.data.dmem ∧ EntryClosed C st.data.dmem ∧ ResultFree C st.data.dmem := fun hT ↦
    have w := (hs.way hT).1
    ⟨w.free, w.closed, w.result⟩
  refine (hX.tab.pub_at (Stp := Stp) hcode hgrow hmal hres h htb hs).bind fun s1 h1 ↦ ?_
  rcases h1 with ⟨σT, d0, hv, hE, h1 | h1⟩ | h1
  · exact (hX.tab.inline_next hcode h hfree (Nat.le_of_lt hnx) hE h1 hfr).mono fun _ ⟨σF', x⟩ ↦ .inr ⟨σF', l, x⟩
  · exact (DPool.next hX hd h hfree hcode hpT h56 hbud hE (hfr h1.2.2.1) h1 hnx).mono fun _ x ↦ .inr x
  · exact .done _ (.inl h1)

/-- **The `DEREF` table's dispatch** (x86-64): from its entry `.LBB507_321` to the `JUMP` table's `.LBB507_429`, or a stop
(`DrowPool.Ok.next`). -/
theorem deref_next {Stp : MachineState → Prop} [AllocEnds Stp] (hd : ClaimDrains rt Sd C.cell C.off) (h : AppendCallSite rt S Sw Sd C m) (hfree : FreeSpec rt S)
    (hgrow : GrowOneStopFor Stp eventGrowOneSym 32 8 rt S) (hmal : MallocSpec rt S)
    (hres : ReserveStopFor Stp coreReserveSym 24 8 rt S) (hcode : Placed code K0)
    (hpT : Placed ProverX64V3Clmul.Execute.TraceRowsClosure0.code KT) (h56 : 56 ≤ Sd) (hbud : rt.budget ≤ Sd + drainFrame)
    {st : MachineState} {σF : RtState} {l : Nat → BitVec 64 × Nat}
    (hs : NextAt .set .deref (K0 + b391Offset) rt S C m σF l st) :
    Eventually (step1 Host.exe) (fun s ↦ Stp s ∨ ∃ (σF' : RtState) (l' : Nat → BitVec 64 × Nat),
      NextAt .deref .jump (K0 + b521Offset) rt S C m σF' l' s) st :=
  derefDP_ok.next (Stp := Stp) hd h hfree hgrow hmal hres hcode hpT h56 hbud (by decide) (by decide) hs

/-- **The `JUMP` table's dispatch** (x86-64): from its entry `.LBB507_429` to the `KECCAK` table's `.LBB507_537`, or a stop
(`DrowPool.Ok.next`). -/
theorem jump_next {Stp : MachineState → Prop} [AllocEnds Stp] (hd : ClaimDrains rt Sd C.cell C.off) (h : AppendCallSite rt S Sw Sd C m) (hfree : FreeSpec rt S)
    (hgrow : GrowOneStopFor Stp eventGrowOneSym 32 8 rt S) (hmal : MallocSpec rt S)
    (hres : ReserveStopFor Stp coreReserveSym 24 8 rt S) (hcode : Placed code K0)
    (hpT : Placed ProverX64V3Clmul.Execute.TraceRowsClosure0.code KT) (h56 : 56 ≤ Sd) (hbud : rt.budget ≤ Sd + drainFrame)
    {st : MachineState} {σF : RtState} {l : Nat → BitVec 64 × Nat}
    (hs : NextAt .deref .jump (K0 + b521Offset) rt S C m σF l st) :
    Eventually (step1 Host.exe) (fun s ↦ Stp s ∨ ∃ (σF' : RtState) (l' : Nat → BitVec 64 × Nat),
      NextAt .jump .kec (K0 + b651Offset) rt S C m σF' l' s) st :=
  jumpDP_ok.next (Stp := Stp) hd h hfree hgrow hmal hres hcode hpT h56 hbud (by decide) (by decide) hs

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.DrowPool.Ok.next
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.deref_next
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.jump_next
