import ProverX64V3Clmul.Runtime.Witness.Joint.Host
import ProverAsm.Commit.X64.StandardSpec
import ProverAsm.Commit.X64.TwiddleCorrect
import ProverX64V3Clmul.Field.Inv
import ProverX64V3Clmul.Ntt.GatheredRun.Closed

/-!
# The credited rows of C4 on the joint host

Each row's credited theorem, its premises instantiated on `hostS` (`Joint/Host.lean`), for the runtime `wrt 64`.

- C4.01 `Standard.standard_spec`: `StandardSpec (wrt 64) (6648 + max 64 invStack)`, `F64::inv`'s contract from its
  placed code and `frobenius`'s (`Field.Inv.inv_spec`), the allocator's and the C library's at `max 64 invStack`.
- C4.02 `twiddle_correct`: `TwiddleSpec`.
- C4.05 `GatheredRun.loop_run`: its premises on the host, the placement of the closure and `LoopCalls k 2384`
  (`NumPlaced.loopCalls`), hold, so its conclusion holds of every state that meets its premises on the state. Those
  (`Site`, `Still`, `AtOctet`, ...) are facts of one dispatch; `task_run` supplies them from the dispatch.
  No state is shown here that meets them: their producer is the transform's caller (`task_run`, `lone_lanes`), which
  is not proved yet.

The preconditions of `standard` and `twiddle` hold in `Witness/Commit.lean` (`standard_pre`, `twiddle_pre`), on a host
of its own.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Witness.Place.Stand

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

/-- **C4.01 on the joint host**: `standard`, `F64::inv` and `frobenius` are placed, and the runtime's contracts hold,
so `standard` meets its contract for the runtime `wrt 64` on `6648 + max 64 invStack` bytes. -/
example : ∃ k ki kg, Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Standard.code k ∧
    Placed ProverX64V3Clmul.Field.F64Inv.code ki ∧ Placed ProverX64V3Clmul.Field.Gf264Frobenius.code kg ∧
    Spec (Kraken.label! ProverAsm.Commit.X64.Standard.invLabel) ProverX64V3Clmul.Field.Inv.InvPre
      ProverX64V3Clmul.Field.Inv.InvPost ∧
    ProverAsm.Statement.Commit.X64.StandardSpec (wrt 64) (6648 + max 64 ProverX64V3Clmul.Field.Inv.invStack) := by
  obtain ⟨k, hk⟩ := placedS_Ntt_AdditiveNttF64Standard
  obtain ⟨ki, hi⟩ := placedS_Field_F64Inv
  obtain ⟨kg, hg⟩ := placedS_Field_Gf264Frobenius
  obtain ⟨⟨-, -, hmc, -, hms, -, hmal, -⟩, -⟩ :=
    stand_contracts (B := 64) (S := max 64 ProverX64V3Clmul.Field.Inv.invStack) (Nat.le_max_left _ _) 0
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, hfree, -⟩, -⟩ :=
    stand_contracts (B := 64) (S := 6648 + max 64 ProverX64V3Clmul.Field.Inv.invStack) (by omega) 0
  have hinv := ProverX64V3Clmul.Field.Inv.inv_spec hi hg
  exact ⟨k, ki, kg, hk, hi, hg, hinv, ProverAsm.Commit.X64.Standard.standard_spec hk (Nat.le_refl _)
    (Nat.le_max_right _ _) hmal hmc hms hinv hfree⟩

/-- **C4.02 on the joint host**: `twiddle` is placed and meets its contract. -/
example : ∃ k, Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Twiddle.code k ∧
    ProverAsm.Statement.Commit.X64.TwiddleSpec := by
  obtain ⟨k, hk⟩ := placedS_Ntt_AdditiveNttF64Twiddle
  exact ⟨k, hk, ProverAsm.Commit.X64.twiddle_correct hk⟩

section
open NativeRustcX64.Sym ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc
open ProverX64V3Clmul.Ntt.GatheredRun

/-- **C4.05 on the joint host**: `GatheredPass::run`'s closure and the numeric code below it are placed, so
`LoopCalls k 2384` holds, and `loop_run`'s conclusion holds of every state that meets its premises on the state. -/
example : ∃ k, Placed ProverX64V3Clmul.Ntt.RunClosure0.code k ∧ LoopCalls k 2384 ∧
    ∀ {D : Disp} {y : GJob} {c : Claim} {m0 : MachineData} {γ : Ghost} {line : BitVec 64 × Nat} {len : Nat}
      {st : MachineState}, Site D y → GrowOk D y → LaneOk y → D.job.tasks = y.gp.step / 8 →
      D.rt.budget + 2384 ≤ D.S → (∀ st, AtStop st → D.stop st) → ClaimOf D.T D.job.tasks c →
      Still D y c m0 st.data.dmem → y.need ≤ 8 * len → AtOctet k y m0 (cellOf D c) line len 0 st →
      γ.tok c.worker = lineTok line → GhostOk D.rt D.T γ st.data.dmem → Solid D γ st.data.dmem →
      (∀ q, InWords (γ.tok c.worker) q → RtMem D.σ D.T D.lines D.mem q) →
      Eventually (RunStepIn Host.exe D.rt.loose (jRd D True (fun _ => y.R) y.W c m0 γ) (jWr D True y.W c m0 γ))
        (fun s => D.stop s ∨ AtDone k D y c m0 γ line st.data.dmem s) st := by
  obtain ⟨k, hk⟩ := placedS_Ntt_RunClosure0
  obtain ⟨_, hf⟩ := placedS_Ntt_StageFill
  obtain ⟨_, hl⟩ := placedS_Ntt_AdditiveNttF64RunLayers
  obtain ⟨_, h0⟩ := placedS_Ntt_RunLayersClosure2
  obtain ⟨_, h1⟩ := placedS_Ntt_RunLayersClosure3
  obtain ⟨_, h2⟩ := placedS_Ntt_RunLayersClosure4
  obtain ⟨_, ht⟩ := placedS_Ntt_AdditiveNttF64Twiddle
  have hC : LoopCalls k 2384 := NumPlaced.loopCalls ⟨hf, hl, h0, h1, h2, ht⟩ hk (Nat.le_refl _)
  exact ⟨k, hk, hC, fun h hG hL htk hN hstop hco S hen O ht hg hpl hh =>
    loop_run hk hC h hG hL htk hN hstop hco S hen O ht hg hpl hh⟩

end

end ProverX64V3Clmul.Runtime.Witness.Joint
