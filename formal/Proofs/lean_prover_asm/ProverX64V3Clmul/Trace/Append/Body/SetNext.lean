module

public import ProverX64V3Clmul.Runtime.StopIn
public import Bridge.ProverAsm.Statement.Prove
public import ProverX64V3Clmul.Trace.Append.Body.SetStart
public import ProverX64V3Clmul.Trace.Append.Body.SetPubFree
public import ProverX64V3Clmul.Trace.Append.Body.SetPoolFree

/-!
# From the `SET` table's tasks' loop's start to the next table's entry (x86-64)

`set_start_next`: from `SetStartAt` for any loop's start `m0`, runtime and lines, `set_start_pub` to the inline path or `POOL`'s
test, then the inline path (`SInline.next`) or the pooled one (`set_atOpen`, `AtSOpen.next`), both to `.LRowSetAppend_321`
(`NextAt .set .deref`). `xor_next` and `xdropped_next` join it to both ways of the `XOR` table's dispatch (`xor_setStart`,
`xdropped_setStart`), so the `MUL` and `SET` tables' dispatches are passed on every path. The only other end is a stop.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open ProverX64V3Clmul.Runtime (AllocEnds ReserveStopFor GrowOneStopFor)
open ProverAsm.Statement (AtAllocFailure)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {K0 KD KS : Nat}

/-- **The `SET` table's dispatch, from its tasks' loop's start to the next table's entry** (x86-64), on its inline path or the
pooled one: from `SetStartAt` at `m0`, `σL` and `l`, with two threads or more the dispatch lock free, `Pool::entry` closed and the
result mutex free at `m0`, to `NextAt .set .deref` for the frees' last runtime and the lines there; or a stop. -/
theorem set_start_next {Stp : MachineState → Prop} [AllocEnds Stp] (hd : ClaimDrains rt Sd C.cell C.off) (h : AppendCallSite rt S Sw Sd C m)
    (hfree : FreeSpec rt S) (hgrow : GrowOneStopFor Stp eventGrowOneSym 32 8 rt S) (hmal : MallocSpec rt S)
    (hres : ReserveStopFor Stp coreReserveSym 24 8 rt S) (hcode : Placed code K0)
    (hpS : Placed ProverX64V3Clmul.Execute.TraceRowsClosure03.code KS) (h56 : 56 ≤ Sd)
    (hbud : rt.budget ≤ Sd + drainFrame) {m0 : MachineData} {σL : RtState} {l : Nat → BitVec 64 × Nat} {st : MachineState}
    (hs : SetStartAt K0 rt S C m m0 σL l st)
    (hfr : 2 ≤ C.T → LockFree C m0.dmem ∧ EntryClosed C m0.dmem ∧ ResultFree C m0.dmem) :
    Eventually (step1 Host.exe) (fun s ↦ Stp s ∨ ∃ (σF : RtState) (l' : Nat → BitVec 64 × Nat),
      NextAt .set .deref (K0 + b391Offset) rt S C m σF l' s) st := by
  refine (set_start_pub (Stp := Stp) hcode hgrow hmal hres h hs hfr).bind fun s1 h1 ↦ ?_
  rcases h1 with ⟨σT, d0, hv, σ, hE, h1 | h1, hw⟩ | h1
  · exact (h1.next hcode h hfree hE hfr).mono fun _ ⟨σF, x⟩ ↦ .inr ⟨σF, l, x⟩
  · exact (set_atOpen hcode h hE h1 (hw h1.2.2.1)).bind fun _ ho ↦
      (ho.next hd h hfree hcode hpS h56 hbud).mono fun _ x ↦ .inr x
  · exact .done _ (.inl h1)

/-- **From the pooled `XOR` publication's opening through the `MUL` and `SET` tables to the next table's entry** (x86-64), or a
stop. -/
theorem xor_next {Stp : MachineState → Prop} [AllocEnds Stp] (hd : ClaimDrains rt Sd C.cell C.off) (h : AppendCallSite rt S Sw Sd C m)
    (hfree : FreeSpec rt S) (hgrow : GrowOneStopFor Stp eventGrowOneSym 32 8 rt S) (hmal : MallocSpec rt S)
    (hres : ReserveStopFor Stp coreReserveSym 24 8 rt S) (hcode : Placed code K0)
    (hpD : Placed ProverX64V3Clmul.Execute.TraceRowsClosure0.code KD)
    (hpS : Placed ProverX64V3Clmul.Execute.TraceRowsClosure03.code KS) (h56 : 56 ≤ Sd)
    (hbud : rt.budget ≤ Sd + drainFrame) {o : MachineState} (ho : AtXOpen K0 rt S C m o)
    {dS σT hv dT σ hc cp dp dJ σ' d2} {mL : MachineData} (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 mL)
    (x : XOpenSt C ((C.Q .xor).idx (C.Q .xor).P 0) mL o.data) :
    Eventually (step1 Host.exe) (fun s ↦ Stp s ∨ ∃ (σF : RtState) (l' : Nat → BitVec 64 × Nat),
      NextAt .set .deref (K0 + b391Offset) rt S C m σF l' s) o :=
  (xor_setStart (Stp := Stp) hd h hfree hgrow hmal hres hcode hpD h56 hbud ho r x).bind fun _ h1 ↦
    h1.elim (fun h1 ↦ .done _ (.inl h1)) fun ⟨_, _, _, h2, h3⟩ ↦
      set_start_next (Stp := Stp) hd h hfree hgrow hmal hres hcode hpS h56 hbud h2 h3

/-- **From the `XOR` table's inline path's frees through the `MUL` and `SET` tables to the next table's entry** (x86-64), or a
stop. -/
theorem xdropped_next {Stp : MachineState → Prop} [AllocEnds Stp] (hd : ClaimDrains rt Sd C.cell C.off) (h : AppendCallSite rt S Sw Sd C m)
    (hfree : FreeSpec rt S) (hgrow : GrowOneStopFor Stp eventGrowOneSym 32 8 rt S) (hmal : MallocSpec rt S)
    (hres : ReserveStopFor Stp coreReserveSym 24 8 rt S) (hcode : Placed code K0)
    (hpD : Placed ProverX64V3Clmul.Execute.TraceRowsClosure0.code KD)
    (hpS : Placed ProverX64V3Clmul.Execute.TraceRowsClosure03.code KS) (h56 : 56 ≤ Sd)
    (hbud : rt.budget ≤ Sd + drainFrame) {st : MachineState} (hs : AtXDropped K0 rt S C m st) :
    Eventually (step1 Host.exe) (fun s ↦ Stp s ∨ ∃ (σF : RtState) (l' : Nat → BitVec 64 × Nat),
      NextAt .set .deref (K0 + b391Offset) rt S C m σF l' s) st :=
  (xdropped_setStart (Stp := Stp) hd h hfree hgrow hmal hres hcode hpD h56 hbud hs).bind fun _ h1 ↦
    h1.elim (fun h1 ↦ .done _ (.inl h1)) fun ⟨_, _, _, h2, h3⟩ ↦
      set_start_next (Stp := Stp) hd h hfree hgrow hmal hres hcode hpS h56 hbud h2 h3

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.set_start_next
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.xor_next
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.xdropped_next
