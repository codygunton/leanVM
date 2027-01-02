module

public import Bridge.ProverAsm.Statement.Runtime.Setup
public import ProverAsm.Runtime.X64.Hrk.Bounds
public import ProverAsm.Runtime.X64.Topology.Stops
import ProverX64V3Clmul.Runtime.TraceBack
import ProverAsm.Heavy

/-!
# A request to the system in `TOPOLOGY`'s setup, that need not get an answer

The contracts of the functions that ask the system (`OnRuns`) say, for each execution, what holds if the call returns. So a walk that makes such a call has one more end, `TopologyInitEnd.request`.

- **`TopoOut`**: the ends of the setup: the calls of `TopoStop`, and the three kinds of `TopologyInitEnd` that need not end;
- **`CallSpec.out`**: a request returns with its postcondition, or it is at such an end;
- **`reads_end`**: a walk that is cut at certain states comes to its goal, or an execution from its start is in such states for ever;
- **`ask_loop`**: a loop that makes one request again while its result asks for it (`Asks`). It comes to its goal, or the request is asked for ever, which is an end too. No bound on these results is asked.
-/

namespace ProverAsm.Runtime.Topo

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk
open ProverX64V3Clmul.DispKit (Trace BackFrom CallThen eventually_of_all_traces)

@[expose] public section

/-- **In each execution of the host's thread the call at `st` comes to `P` if it returns.** Nothing is said of whether it returns. -/
def OnRuns [Host] : Hrk.CallRel := fun st P ↦ ∀ t, Trace t → (t 0).data.fsBase = Host.tp → CallThen t st P

/-- **The ends of the setup**, with the named calls of `TopoStop` as its stops. -/
abbrev TopoOut [Host] : MachineState → Prop := TopologyInitEnd TopoStop

/-- **A contract whose run may come to one of these ends.** -/
def TopoOrOut [Host] (entry : Int64) (P : MachineData → Prop) (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ∨ TopoOut st) ⟨m, entry⟩

end

public section

variable [Host] {rt : Runtime} {st : MachineState}

instance : Coe (TopoStop st) (TopoOut st) := ⟨.stop⟩

theorem _root_.ProverAsm.Runtime.TopoStop.out (h : TopoStop st) : TopoOut st := .stop h

theorem TopoOut.done {Q : MachineState → Prop} (h : TopoOut st) : Eventually (step1 Host.exe) (fun st ↦ Q st ∨ TopoOut st) st := .done _ (.inr h)

theorem TopoOut.of_call (c : TopoCall) {k : Nat} (hp : NativeRustcX64.Placed c.place.1 k) (h : st.pc = Kraken.label! c.place.2.2 ∧ retOf st.data = Host.addrOf (k + c.place.2.1))
    (hw : c.Why st.data) : TopoOut st := .stop (.of_call c hp h hw)

variable {entry : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}

/-- A contract with the named calls alone is one with all ends. -/
theorem _root_.ProverAsm.Runtime.TopoOrStop.out (h : TopoOrStop entry P Q) : TopoOrOut entry P Q := fun m hm ↦ (h m hm).mono fun _ ↦ Or.imp_right .stop

theorem TopoOrOut.call (h : TopoOrOut entry P Q) (hpc : st.pc = entry) (hP : P st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf st.data ∧ rspOf st'.data = rspOf st.data + 8#64 ∧ Q st.data st'.data) ∨ TopoOut st') st := by
  obtain ⟨m, pc⟩ := st
  subst hpc
  exact h m hP

/-- The address of `errno` at a call, from the library's contract. -/
theorem errnoFrom {S : Nat} {σ : RtState} {e : BitVec 64} {m : MachineData} (h : ErrnoLocationSpec rt S e) (hm : CallPre rt S σ m) : ErrnoFrom m e := (h σ m hm).mono fun _ h ↦ ⟨⟨h.1, h.2.1⟩, h.2.2.2.1⟩

/-- **A request returns with its postcondition, or it need not get an answer.** -/
theorem request_out {l : Label} (hl : l ∈ topoRequests) (hsys : l = "syscall" → reg st.data .rdi = 318#64 ∨ reg st.data .rdi = 332#64) (hpc : st.pc = Kraken.label! l) {R : MachineState → Prop} (h : OnRuns st R) :
    Eventually (step1 Host.exe) (fun r ↦ R r ∨ TopoOut r) st := by
  by_cases hu : ∃ t, Trace t ∧ t 0 = st ∧ ∀ j, 0 < j → ¬ BackFrom st.data (t j)
  · obtain ⟨t, h1, h2, h3⟩ := hu
    exact .done _ (.inr (.request ⟨l, hl, hpc, hsys, t, h1, h2, .inl h3⟩))
  · refine .ofThread fun hb ↦ eventually_of_all_traces fun t ht h0 ↦ ?_
    rcases h t ht (by rw [h0]; exact hb) 0 h0 with ⟨j, -, hj⟩ | hn
    · exact ⟨j, .inl hj⟩
    · exact absurd ⟨t, ht, h0, hn⟩ hu

/-- **A contract of a function that asks the system**, at a call. -/
theorem _root_.ProverAsm.Runtime.Hrk.CallSpec.out {l : Label} (h : CallSpec OnRuns l P Q) (hpc : st.pc = Kraken.label! l) (hP : P st.data) (hl : l ∈ topoRequests := by decide)
    (hsys : l = "syscall" → reg st.data .rdi = 318#64 ∨ reg st.data .rdi = 332#64 := by exact fun h ↦ absurd h (by decide)) :
    Eventually (step1 Host.exe) (fun r ↦ (r.pc = retOf st.data ∧ rspOf r.data = rspOf st.data + 8#64 ∧ Q st.data r.data) ∨ TopoOut r) st :=
  request_out hl hsys hpc (h.apply hpc hP)

/-- `CallSpec.out` in a walk whose goal `G` has the setup's ends: what is left is the return. -/
theorem _root_.ProverAsm.Runtime.Hrk.CallSpec.go {l : Label} {G : MachineState → Prop} (h : CallSpec OnRuns l P Q) (hpc : st.pc = Kraken.label! l) (hP : P st.data) (hG : ∀ r, TopoOut r → G r)
    (k : ∀ r, (r.pc = retOf st.data ∧ rspOf r.data = rspOf st.data + 8#64 ∧ Q st.data r.data) → Eventually (step1 Host.exe) G r) (hl : l ∈ topoRequests := by decide)
    (hsys : l = "syscall" → reg st.data .rdi = 318#64 ∨ reg st.data .rdi = 332#64 := by exact fun h ↦ absurd h (by decide)) :
    Eventually (step1 Host.exe) G st :=
  (h.out hpc hP hl hsys).bind fun _ hr ↦ hr.elim (k _) fun hr ↦ .done _ (hG _ hr)

/-- **A loop that makes a request again while its result asks for it.** `Inv` holds at its head. From there each run comes to the goal, or to the request of `l` that returns to `a` with RSP `sp`;
from its return, to the goal, or to the head again if the result asks for it. -/
theorem ask_loop {l : Label} (hl : l ∈ topoRequests) {e : BitVec 64} {a : Int64} {sp : BitVec 64} {Inv Goal : MachineState → Prop} (out : ∀ s, TopoOut s → Goal s)
    (step : ∀ s, Inv s → Eventually (step1 Host.exe) (fun c ↦ Goal c ∨ (c.pc = Kraken.label! l ∧ retOf c.data = a ∧ rspOf c.data + 8#64 = sp ∧ ErrnoFrom c.data e ∧
      Eventually (step1 Host.exe) (fun r ↦ Goal r ∨ (r.pc = a ∧ rspOf r.data = sp ∧ Eventually (step1 Host.exe) (fun s' ↦ Goal s' ∨ (Asks e l r.data ∧ Inv s')) r)) c)) s)
    (hs : Inv st) (hn : l ≠ "syscall" := by decide) : Eventually (step1 Host.exe) Goal st := by
  refine Eventually.ofThread fun hb ↦ eventually_of_all_traces fun t ht h0 ↦ Classical.byContradiction fun hg ↦ ?_
  have hb0 : (t 0).data.fsBase = Host.tp := by rw [h0]; exact hb
  have no : ∀ j, ¬ Goal (t j) := fun j hj ↦ hg ⟨j, hj⟩
  -- One round: the request, its return, the head again.
  have round : ∀ i, Inv (t i) → ∃ c r s, i ≤ c ∧ c < r ∧ r ≤ s ∧ ((t c).pc = Kraken.label! l ∧ retOf (t c).data = a ∧ rspOf (t c).data + 8#64 = sp ∧ ErrnoFrom (t c).data e) ∧
      ((t r).pc = a ∧ rspOf (t r).data = sp ∧ Asks e l (t r).data) ∧ Inv (t s) := fun i hi ↦ by
    obtain ⟨c, h1, h2⟩ := (step _ hi).along_trace ht hb0 rfl
    obtain ⟨c1, c2, c3, ce, c4⟩ := h2.resolve_left (no c)
    obtain ⟨r, h3, h4⟩ := c4.along_trace ht hb0 rfl
    obtain ⟨r1, r2, r3⟩ := h4.resolve_left (no r)
    obtain ⟨s, h5, h6⟩ := r3.along_trace ht hb0 rfl
    obtain ⟨s1, s2⟩ := h6.resolve_left (no s)
    refine ⟨c, r, s, h1, Nat.lt_of_le_of_ne h3 fun h ↦ ?_, h5, ⟨c1, c2, c3, ce⟩, ⟨r1, r2, s1⟩, s2⟩
    rw [← h] at r2
    bv_omega
  obtain ⟨c, -, -, -, -, -, ⟨c1, c2, c3, he⟩, -, -⟩ := round 0 (h0 ▸ hs)
  have inv : ∀ N, ∃ s, N ≤ s ∧ Inv (t s) := fun N ↦ by
    induction N with
    | zero => exact ⟨0, Nat.le_refl _, h0 ▸ hs⟩
    | succ N ih =>
      obtain ⟨s, h1, h2⟩ := ih
      obtain ⟨_, _, s', h3, h4, h5, -, -, h6⟩ := round s h2
      exact ⟨s', by omega, h6⟩
  -- After the first request there is always one more return that asks again.
  refine no c (out _ (.request ⟨l, hl, c1, fun h ↦ absurd h hn, fun n ↦ t (c + n), fun n ↦ ht (c + n), rfl, .inr ⟨e, he, fun N ↦ ?_⟩⟩))
  obtain ⟨s, h1, h2⟩ := inv (c + N)
  obtain ⟨_, r, _, h3, h4, -, -, ⟨r1, r2, r3⟩, -⟩ := round s h2
  refine ⟨r - c, by omega, ?_⟩
  show BackFrom (t c).data (t (c + (r - c))) ∧ Asks e l (t (c + (r - c))).data
  rw [show c + (r - c) = r by omega]
  exact ⟨⟨r1.trans c2.symm, r2.trans c3.symm⟩, r3⟩

/-- A contract with less asked, and less said. -/
theorem _root_.ProverAsm.Runtime.Hrk.CallSpec.weaken {l : Label} {P' : MachineData → Prop} {Q' : MachineData → MachineData → Prop} (h : CallSpec OnRuns l P Q) (hP : ∀ m, P' m → P m)
    (hQ : ∀ m m', P' m → Q m m' → Q' m m') : CallSpec OnRuns l P' Q' := fun m hm t ht hb i hi ↦
  (h m (hP m hm) t ht hb i hi).imp_left fun ⟨j, hj, h1, h2, h3⟩ ↦ ⟨j, hj, h1, h2, hQ _ _ hm h3⟩

/-- **A walk that is cut at certain states** (`Cut`), from its start `st`: it comes to its goal, or there is an execution from the start that after each place is in such a state once more. -/
theorem reads_end {Goal Cut : MachineState → Prop}
    (step : ∀ s, Cut s → Eventually (step1 Host.exe) (fun r ↦ Goal r ∨ (rspOf r.data ≠ rspOf s.data ∧ Eventually (step1 Host.exe) (fun s' ↦ Goal s' ∨ Cut s') r)) s)
    (start : Eventually (step1 Host.exe) (fun s ↦ Goal s ∨ Cut s) st) :
    Eventually (step1 Host.exe) (fun s ↦ Goal s ∨ (s = st ∧ ∃ t : Nat → MachineState, Trace t ∧ t 0 = st ∧ ∀ N, ∃ j, N ≤ j ∧ Cut (t j))) st := by
  by_cases hu : ∃ t : Nat → MachineState, Trace t ∧ t 0 = st ∧ ∀ N, ∃ j, N ≤ j ∧ Cut (t j)
  · exact .done _ (.inr ⟨rfl, hu⟩)
  refine Eventually.ofThread fun hb ↦ eventually_of_all_traces fun t ht h0 ↦ Classical.byContradiction fun hn ↦ hu ⟨t, ht, h0, fun N ↦ ?_⟩
  have hb0 : (t 0).data.fsBase = Host.tp := by rw [h0]; exact hb
  have no : ∀ j, ¬ Goal (t j) := fun j hj ↦ hn ⟨j, .inl hj⟩
  have cuts : ∀ N, ∃ j, N ≤ j ∧ Cut (t j) := fun N ↦ by
    induction N with
    | zero =>
      obtain ⟨j, -, hj⟩ := start.along_trace ht hb0 h0
      exact ⟨j, Nat.zero_le _, hj.resolve_left (no j)⟩
    | succ N ih =>
      obtain ⟨i, h1, h2⟩ := ih
      obtain ⟨r, h3, h4⟩ := (step _ h2).along_trace ht hb0 rfl
      obtain ⟨h5, h6⟩ := h4.resolve_left (no r)
      obtain ⟨j, h7, h8⟩ := h6.along_trace ht hb0 rfl
      have : i ≠ r := fun h ↦ h5 (h ▸ rfl)
      exact ⟨j, by omega, h8.resolve_left (no j)⟩
  exact cuts N

end

#guard_axioms reads_end
#guard_axioms request_out
#guard_axioms ask_loop

end ProverAsm.Runtime.Topo
