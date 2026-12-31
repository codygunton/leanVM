import ProverX64V3Clmul.Execute.Frozen.P06.CompletedEvents
import ProverX64V3Clmul.Execute.WalkMem.Success
import ProverAsm.Model.Segments.WalkEntries

/-!
# Three gaps of the frozen `completedEvents` are not empty in what they ask of memory (x86-64)

Each theorem takes one premise of the frozen text and shows that it admits the bad case of a gap. So the text does not exclude the case by that premise.

- `clause1_admits` (`h_walkIn`): from a state that meets the premises with the stop `never`, another one that meets them with a stop at a stream that the run does not have. The model's walk ends well in both.
- `threads_admits` (`h_threadsFit`): `TOPOLOGY` can hold `2 ^ 64 + 1` threads, where the code's sum of the two words is 1.
- `launch_word` (`h_laterHead`): the launch has `IN_TASK`'s address in the frame's word at 64, which no premise at the loop's head names.

**Not shown**: a state that meets all premises of a clause; and that the code then fails. So this is no disproof of the frozen text. By reading, the code panics in the first case, does not dispatch in the second, and
does not write the word in the third.
-/

namespace Frozen.P06

open NativeRustcX64 Kraken.X64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.Execute (Mem Run Plan WalkState walk walkStep walkHead walk_eq_step walkStep_eq_M walkStepM_entries)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (segmentCount)
open LeanVM.Semantics (KeccakState)
open ProverX64V3Clmul ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.WalkMem ProverX64V3Clmul.Execute.SegRun.Top

/-! ## Clause 1: the stop's stream -/

/-- **For the model, a stop at a stream that the run does not have is no stop.** -/
theorem walk_out {plan : Plan} {p q n : Nat} (ks : Array KeccakState) (m : Mem GPow) (r : Run) (hq : r.streams.size ≤ q) :
    walk plan (.at p q n) ks m r = walk plan .never ks m r := by
  have key : ∀ (k : Nat) (ks : Array KeccakState) (m : Mem GPow) (r : Run), ProverAsm.Model.Execute.maxSteps - r.steps ≤ k → r.streams.size ≤ q →
      walk plan (.at p q n) ks m r = walk plan .never ks m r := by
    intro k
    induction k with
    | zero | succ k ih =>
      intro ks m r hk hq
      have h1 : plan.reached (.at p q n) r = false := by
        have : r.streams[q]? = none := Array.getElem?_eq_none hq
        unfold ProverAsm.Model.Execute.Plan.reached
        split <;> simp [this]
      have h2 : plan.reached .never r = false := by
        unfold ProverAsm.Model.Execute.Plan.reached
        split <;> rfl
      rw [walk, walk, h1, h2]
      split
      · rfl
      · rfl
      · simp only [Bool.false_eq_true, ite_false]
        split
        · rfl
        · rename_i m' r' ks' hs
          have hst := ProverAsm.Model.Execute.walkStep_steps hs
          first
          | omega
          | exact ih ks' m' r' (by omega) (by
              have := congrArg Array.size (walkStepM_entries ((walkStep_eq_M plan ks m r).trans hs))
              simp only [Run.entries, Array.size_map] at this
              omega)
  exact key _ ks m r le_rfl hq

/-- The machine `m` with another pointer to its `Stop`. -/
def withStop (m : MachineData) (a : BitVec 64) : MachineData := { m with regs := m.regs.set64 .r9 a }

/-- **The premise of clause 1 for another stop**: any 24 bytes at `a` that hold it, off what the walk writes and off its stack. So the premise does not bound the stop's stream. -/
theorem pre_withStop [Host] {K : MemWalkKit} {rt : Runtime} {S : Nat} {σ : RtState} {plan : Plan} {prog} {x : WalkState GPow} {es stop stop' bl tb} {m : MachineData}
    {a : BitVec 64} (h : WalkMemPre K rt S σ plan prog x es stop bl tb m) (hs : StopAtE m.dmem a stop') (ho : Mapped m.dmem a 24 ∧ NoWrap a 24 ∧
      ∀ p, InRange a 24 p → ¬ WalkW m bl p ∧ ¬ scratchRet m (S + walkFrame) p) : WalkMemPre K rt S σ plan prog x es stop' bl tb (withStop m a) :=
  { h with stop := hs, stopOk := ho }

/-- **A state that meets the premises of clause 1 on the walk, and not `WalkIn`**: one from which the walk without a stop ends well, with a stop at a stream `q` that the run
does not have. The model walks past it. The code reads `streams[q]` when it comes to the pc `p`, and its bounds check fails. -/
theorem clause1_admits [Host] {K : MemWalkKit} {rt : Runtime} {S : Nat} {σ : RtState} {plan : Plan} {prog} {x : WalkState GPow} {es stop bl tb} {m : MachineData}
    {a : BitVec 64} {p q n : Nat} {r} (h : WalkMemPre K rt S σ plan prog x es stop bl tb m) (hw : walk plan .never x.2.2 x.1 x.2.1 = .ok r) (hq : x.2.1.streams.size ≤ q)
    (hs : StopAtE m.dmem a (.at p q n)) (ho : Mapped m.dmem a 24 ∧ NoWrap a 24 ∧ ∀ p, InRange a 24 p → ¬ WalkW m bl p ∧ ¬ scratchRet m (S + walkFrame) p) :
    walk plan (.at p q n) x.2.2 x.1 x.2.1 = .ok r ∧ WalkMemPre K rt S σ plan prog x es (.at p q n) bl tb (withStop m a) ∧ ¬ WalkIn (.at p q n) x :=
  ⟨(walk_out _ _ _ hq).trans hw, pre_withStop h hs ho, fun hin ↦ absurd (hin.stopIn p q n rfl) (by omega)⟩

/-! ## Clause 2: the number of threads -/

/-- **`TOPOLOGY` with `2 ^ 64 - 1` and `2` workers is ready for `2 ^ 64 + 1` threads**; the code's sum of the two words is `1`. The model cuts each loop of 22 entries or more
into two segments at least, the code into one at most, and so it dispatches none. -/
theorem threads_admits [Kraken.Labels] {d : DataMem} (h0 : WordAt d (addrOf topologyLabel) 8 (2 ^ 64 - 1)) (h1 : WordAt d (addrOf topologyLabel + 8#64) 8 2)
    (h2 : WordAt d (addrOf topologyLabel + 16#64) 4 0) : TopologyAt (2 ^ 64 + 1) d ∧ (BitVec.ofNat 64 (2 ^ 64 - 1) + BitVec.ofNat 64 2).toNat = 1 ∧
      ∀ n, 22 ≤ n → 2 ≤ segmentCount n (2 ^ 64 + 1) ∧ segmentCount n 1 ≤ 1 :=
  ⟨⟨_, _, h0, h1, h2, by norm_num, by norm_num⟩, by decide, fun n hn ↦ by
    simp only [segmentCount, ProverAsm.Model.Segments.firstIter, ProverAsm.Model.Segments.minIterations]
    omega⟩

/-- **The launch needs the frame's word at `64`**: `IN_TASK`'s address. Clause 2's second arm does not name the word, and the code from 44 to 2006 does not write it. -/
theorem launch_word [Host] {c : SegRun.Top.Ctx} {s t yp : WalkState GPow} {p n es bl own σ tb ob} {st : MachineState} (h : LaunchSeed c s t yp p n es bl own σ tb ob st) :
    WordAt st.data.dmem (c.R + 64#64) 8 (σ.tls 0 + addrOf inTaskDtpoffLabel).toNat := by
  obtain ⟨-, -, -, -, -, -, ⟨it, hs, rfl⟩, -⟩ := h
  exact hs.inTask

end Frozen.P06

#guard_axioms Frozen.P06.clause1_admits
#guard_axioms Frozen.P06.threads_admits
#guard_axioms Frozen.P06.launch_word
