import ProverX64V3Clmul.Runtime.Witness.Joint.States.TablesBack
import ProverX64V3Clmul.Shim.ProveJoin.Rows.Tables
import ProverAsm.Heavy

/-!
# `prove_execution` after the table sumcheck, with two threads

**`claims_at_two`**: all clauses of the state at 5290 in `TableClaimsInExecution` (`Shim/ProveJoin/Rows/Tables.lean`) hold together, with a ready pool of two threads whose second worker is there. The state is that of the sumcheck's return
in `TablesBack.lean`, now with all blocks that `prove_execution` holds.

**What it does not show**: that a run of the prover comes to this state.
-/

namespace ProverAsm.Witness.TablesCut

open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows
open ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages
open ProverAsm.Model.Transcript (ProverState)
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Witness.BodyState ProverAsm.Witness.CommitTwo ProverAsm.Witness.SmallInput ProverAsm.Witness.EntryProve ProverAsm.Witness.BusCut
open ProverAsm.Witness.BusTwo hiding At
open ProverAsm.Witness.Commit (Ent w usizeAt_of)
open ProverAsm.Witness.LaterCall (σL)
open ProverAsm.Witness.Grown hiding At
open ProverAsm.Witness.WarmProve (ThreadFacts scW cellW)
open ProverX64V3Clmul.Shim.ProveJoin.Rows ProverX64V3Clmul.Shim.ProveJoin.Examples
open ProverAsm.Witness.StepState
open ProverX64V3Clmul.Shim.ProveJoin.BusTables hiding fw
open XmssAsm.Witness (HoldsAt)

set_option maxRecDepth 100000

section
variable [Host] [End] {G C : Label → Nat} {σ σ2 : RtState} {d d2 : DataMem} {W : Witness} {z : List E × E} {ps : ProverState} {sp sp1 sp2 : Sponge} {q : List K} {s : BusState} {xi : E} {bytes b2 : List UInt8} {ret : Nat} {chi : List E}
variable (L : Later G C σ σ2 d d2 W z ps sp q s xi sp1 bytes ret sp2 b2 chi)
include L

local notation "dN" => dmB d2 W (restR W z ps sp q s xi sp2 (ps.proof ++ bytes ++ b2) ret chi)

theorem Later.inBus : ∀ e ∈ busE (argsE W ps sp) s, HoldsAt dN e.1 e.2.2 := fun _ he ↦ L.holds (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ he))))

/-- **The bus's result, the columns and the commitment** are still there. -/
theorem Later.after : AfterBus (ownT ++ newR) 2 sInput W z (mxC (dxC G C W)) (argsE W ps sp) s aQ q ⟨aEv, aTb, aNodes⟩ aZ (mB regsB dN) := by
  have V := L.call.vals.base
  have ncol : (colsP W).length = 210 := (colsP_ok V.honest).1
  have h1 : ∀ c ∈ ownD, c ∈ ownT ++ newR := fun _ h ↦ List.mem_append_left _ ((ownT_iff _).2 (.inl h))
  have h2 : ∀ c ∈ busB, c ∈ ownT ++ newR := fun _ h ↦ List.mem_append_left _ ((ownT_iff _).2 (.inr (List.mem_cons_of_mem _ (List.mem_append_right _ h))))
  exact {
    data := ⟨rfl, colsA_E W ps sp⟩
    views := views_at V h1
    columns := fun i hi ↦ by
      have hi : i < 210 := by rw [← ncol]; exact hi
      rw [show (argsE W ps sp).colBufs.getD i 0 = bufP W i from bufs_get hi]
      exact (col_mem V L.inMem hi).1
    commitment := commitment_at L.inMem V (L.proc.mapped (by decide +kernel)) rfl fun b hb ↦ h1 _ (List.mem_append_left _ (List.mem_append_right _ (cols_ok.2.2.2 b hb).1))
    claims := by rw [xf_eq]; exact claims_in L.inBus L.call.vals.point h2
    point := by rw [xf_eq]; exact ⟨_, (point_in L.inBus L.call.vals.point h2).1, (point_in L.inBus L.call.vals.point h2).2.1⟩ }

end

section
variable [Host] [End] {G C : Label → Nat} {σ σ2 : RtState} {d d2 : DataMem} {W : Witness} {z : List E × E} {ps : ProverState} {sp sp1 sp2 : Sponge} {q : List K} {s : BusState} {xi : E} {bytes b2 : List UInt8} {ret : Nat} {chi : List E}

/-- **All clauses of the state at 5290 hold.** -/
theorem Later.claimsAt (L : Later G C σ σ2 d d2 W z ps sp q s xi sp1 bytes ret sp2 b2 chi) {m : MachineData} (hm : m = mB regsB (dmB d2 W (restR W z ps sp q s xi sp2 (ps.proof ++ bytes ++ b2) ret chi))) :
    ∃ W' z ps sp0 own a s xi chi ts sp bytes psv q stack bufs zb, BusStart sInput W' z ps ∧ ProverAsm.Model.Transcript.Holds ps.fs sp0 ∧ ts.map ProverAsm.Contract.Bus.toInput = busInputs a s xi ∧
      transcriptRun ((tableStart a.L a.colsA).bind fun y ↦ (tableSumcheckA y.1.point ts).bind fun c ↦ .ret (y, c)) sp0 = some (((s, xi), chi, ts.flatMap fun t ↦ (tableClaim chi t).2), sp, bytes) ∧
      ExecKept ProverAsm.Witness.States.holeLib sC (held σL) none 2 pE wE tbP cellW (C scratchDtpoffLabel) (scW C) [] [] (mxC (dxC G C W)) (held σ2) 2 pE wE (scW C) own 0 m ∧
      TranscriptNow own (held σ2) m.dmem (xf (mxC (dxC G C W)) 960) ⟨sp0, ps.proof, [], psv⟩ sp bytes ∧
      TableClaimsHeld own m.dmem (xf (mxC (dxC G C W)) 1712) chi ts ∧ AfterBus own 2 sInput W' z (mxC (dxC G C W)) a s q stack bufs zb m := by
  subst hm
  have V := L.call.vals
  have h := V.base.honest
  have hc := colsA_E W ps sp
  refine ⟨W, z, ps, sp, ownT ++ newR, argsE W ps sp, s, xi, chi, tablesOf (argsE W ps sp) s xi, sp2, bytes ++ b2, (psT sp2 (ps.proof ++ bytes ++ b2)).heap, aQ, q, ⟨aEv, aTb, aNodes⟩, aZ,
    V.base.start, V.base.holds, ?_, ?_, L.proc.kept (by show (0x3FE490#64 : BitVec 64) = _; decide), ?_, by rw [xf_eq]; exact res_held L.inRes h hc L.point fun _ h ↦ List.mem_append_right _ h, L.after⟩
  · have e := callArgs_inputs L.call.values xi (⟨0, 0, [], [], [], L1⟩ : LiveBlocks) gP (psT sp1 (ps.proof ++ bytes))
    have e1 : (callArgs (argsE W ps sp) s xi ⟨0, 0, [], [], [], L1⟩ gP (psT sp1 (ps.proof ++ bytes))).ts = tablesOf (argsE W ps sp) s xi := List.map_congr_left fun t _ ↦ call_tab _ t
    rw [e1] at e
    exact e
  · show transcriptRun ((tableStart W.layout (argsE W ps sp).colsA).bind _) sp = _
    rw [hc, ProverAsm.Contract.Bus.transcriptRun_bind, V.run, Option.bind_some, ProverAsm.Contract.Bus.transcriptRun_bind, L.run]
    show some (_, _, bytes ++ (b2 ++ [])) = _
    rw [List.append_nil]
  · refine ⟨L.good.1, ⟨0x100000#64, aPf⟩, by rw [xf_eq, ← List.append_assoc]; exact L.psPre.1, fun b hb ↦ ?_⟩
    obtain rfl := List.mem_singleton.1 (show b ∈ [(aPf, 0x100000)] from hb)
    exact List.mem_append_left _ ((ownT_iff _).2 (.inr (by decide +kernel)))

end

/-! ## On the host -/

open ProverAsm.Witness.ColdLib ProverAsm.Witness.CallHost ProverAsm.Witness.SeqHost ProverAsm.Witness.PlaceCells
open ProverAsm.Witness.Place.All

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- **The state after the table sumcheck can hold** (the clauses of `TableClaimsInExecution` at 5290): with the library `holeLib`, whose contracts hold, on a host with the prover's code, and with a ready pool of two threads whose second
worker is there. -/
theorem claims_at_two : ∃ cd S σ pool wp tb cell off sc mx σ2 pool2 wp2 sc2, ∃ st : MachineState, Placed execCode cd ∧ PoolReady σ2 2 pool2 wp2 cell sc2 st.data.dmem ∧ σ2.tls 1 ≠ 0 ∧ st.pc = Host.addrOf (cd + (tableCall + 1)) ∧
    ∃ W z ps sp0 own a s xi chi ts sp bytes psv q stack bufs zb, BusStart sInput W z ps ∧ ProverAsm.Model.Transcript.Holds ps.fs sp0 ∧ ts.map ProverAsm.Contract.Bus.toInput = busInputs a s xi ∧
      transcriptRun ((tableStart a.L a.colsA).bind fun y ↦ (tableSumcheckA y.1.point ts).bind fun c ↦ .ret (y, c)) sp0 = some (((s, xi), chi, ts.flatMap fun t ↦ (tableClaim chi t).2), sp, bytes) ∧
      ExecKept ProverAsm.Witness.States.holeLib S σ none 2 pool wp tb cell off sc [] [] mx σ2 2 pool2 wp2 sc2 own 0 st.data ∧
      TranscriptNow own σ2 st.data.dmem (xf mx 960) ⟨sp0, ps.proof, [], psv⟩ sp bytes ∧
      TableClaimsHeld own st.data.dmem (xf mx 1712) chi ts ∧ AfterBus own 2 sInput W z mx a s q stack bufs zb st.data := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨cd, hc⟩ : ∃ cd, Placed execCode cd := execution2
  obtain ⟨σ, d, W, z, ps, sp, q, s, xi, sp1, bytes, P⟩ := now_exists (retW cd)
  obtain ⟨σ2, d2, sp2, b2, chi, L⟩ := later_exists P
  exact ⟨cd, _, _, _, _, _, _, _, _, _, held σ2, pE, wE, scW (startOf cellsAt), ⟨mB regsB (dmB d2 W (restR W z ps sp q s xi sp2 (ps.proof ++ bytes ++ b2) (retW cd) chi)), Host.addrOf (cd + (tableCall + 1))⟩, hc, L.proc.now.ready, L.proc.now.second, rfl, L.claimsAt rfl⟩

#guard_axioms claims_at_two

end ProverAsm.Witness.TablesCut
