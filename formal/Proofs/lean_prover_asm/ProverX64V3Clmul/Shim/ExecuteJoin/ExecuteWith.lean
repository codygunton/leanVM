import ProverX64V3Clmul.Shim.ExecuteJoin.Texts
import ProverAsm.Contract.Prove.PublishCaller
import ProverX64V3Clmul.Execute.ExecOnce.CallEnds
import ProverX64V3Clmul.Execute.ExecOnce.ProgramPages
import ProverX64V3Clmul.Execute.ExecOnce.OnceFaultNarrow
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverX64V3Clmul.Execute.ExecOnce.EnvLookupOf
import ProverX64V3Clmul.Shim.ExecuteWith
import ProverAsm.Heavy

/-!
# `execute_with` in the call from `leanvm_prover_execute` (x86-64)

**`executeWith_ends`**: the piece `ExecuteWithEnds` holds.

The theorems on `execute_once` speak of a call of `cpu::prove`, which has the rate in R9, from 1 to 4 (`PublishStart`). The call of `cpu::execute::execute` has no argument there. But these theorems take the state at that call only as the
point from which they count, and no code starts there. So they hold also for the same state with a 1 in R9 (`asRate`).
-/

namespace ProverX64V3Clmul.Shim.ExecuteJoin

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.End (EntryTypes HeapBlock)
open ProverAsm.Model.End.Repr (callRepr)
open ProverAsm.Runtime.Spawn (StartRefused)
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Runtime (AllocAbort)

/-- The state at the call of `cpu::execute::execute`, with a 1 in R9. -/
private def asRate (m2 : MachineData) : MachineData := { m2 with regs := m2.regs.set64 .r9 1 }

section
variable [Host]

/-- **The stops of a call from `s0`**, where its contract holds for each pair of ends that the two setups have. -/
private theorem named_stops {rt : Runtime} {tb : BitVec 64} {off kl : Nat} {d : DataMem} {s0 : MachineState} {P : (MachineState → Prop) → Prop}
    (h : ∀ Et Ep : MachineState → Prop, (PoolUninit d → SetupsEnd Et Ep rt tb off) → P fun st ↦ (AllocAbort st ∨ SetupStopOf Et Ep rt tb off s0 st) ∨ ¬ Runs Host.exe s0 st)
    (hC : PoolUninit d → SetupConditions rt tb off kl StartRefused s0) :
    ∃ Stp, P Stp ∧ ∀ st, Runs Host.exe s0 st → Stp st → AllocAbort st ∨ PoolUninit d ∧ NamedSetupStop rt tb off kl StartRefused s0 st := by
  by_cases hu : PoolUninit d
  · exact ⟨_, h _ _ fun hu ↦ (hC hu).ends, fun st hr h ↦ (h.resolve_right fun hn ↦ hn hr).imp_right fun h ↦ ⟨hu, namedSetupStop_of h⟩⟩
  · exact ⟨_, h (fun _ ↦ False) (fun _ ↦ False) fun h ↦ absurd h hu, fun st hr h ↦ (h.resolve_right fun hn ↦ hn hr).imp_right fun h ↦
      (h.elim (fun ⟨_, _, _, _, h⟩ ↦ h.1) fun ⟨_, _, _, _, _, h⟩ ↦ h.1).elim⟩

/-- The start of a published run at the call, with a 1 in R9. -/
private theorem rate_start {c : Call} {k : Nat} {σ : RtState} {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {p : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m2 : MachineData}
    (h : AtExecute c k σ M t p bl m2) (hp : addrOf hrkPathError ≠ 0) : PublishStart c.rt c.tb c.off c.S c.x p bl 1 σ (shared c M t) (asRate m2) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _, h11, h12, h13⟩ := id h.args
  have I := h.memory.image
  exact publish_start (σs := c.σ) (ms := c.m) ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, rfl, h11, h12, h13⟩
    ⟨h.memory.shared, h.memory.inputs, h.memory.hole, ⟨I.link, I.file, { I.loader with }, { I.held with }⟩, h.memory.off, h.memory.live⟩
    ⟨h.places.progRes, fun b hb q hq hx ↦ (h.places.live b (h4 b hb) q hq).2.1 hx, h.places.pubProg, h.places.pubRes, h.places.pubGot⟩ (by omega) hp

/-- **`execute_with` at the call from `cpu::execute::execute`**: it returns with the executor's result, or an allocation fails, or a setup of this call stops at an end with a name. -/
theorem executeWith_ends : ExecuteWithEnds := by
  intro c k ke σ M t p bl m2 m run hl hc ha hw hrun hC
  obtain ⟨c1, c2, c3⟩ := execCode_of_listPlaced hl.1
  obtain ⟨⟨_, hpl⟩, ⟨_, hps⟩, ⟨_, hkm⟩, hvar, hget⟩ := execFns_of_listPlaced hl.1 hl.2
  obtain ⟨kw, hkw⟩ : ∃ k, Placed Execute.ExecuteExecuteWith.code k :=
    hl.1 (Execute.ExecuteExecuteWith.entryLabel, _) (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? (i := 2) rfl, List.mem_of_getElem? (i := 9) rfl⟩)
  have hst := rate_start ha hc.execLink.path
  have hld : ExecLoaded (fun q ↦ callMine c.S (asRate m2) q ∨ HeldMem σ (shared c M t) q) σ (asRate m2) c.tb c.off := { ha.loaded with loader := { ha.loaded.loader with } }
  obtain ⟨r1, r2, r3⟩ := hc.room
  have hfr : Execute.SegRun.workerFrame = 2096 := rfl
  have hwk : Execute.WalkMem.walkFrame = 2688 := rfl
  have hdr : drainFrame = 128 := rfl
  have hsg : segRunFrame = 5136 := rfl
  have hTe : c.Te = c.n - 976 - 48 := rfl
  have he1 : entryFrame = 976 := rfl
  have he2 : coreFrame = 48 := rfl
  rw [hfr, hwk, hdr, hsg, he1, he2] at r2
  have h1 : c.rt.budget + 6128 ≤ c.rt.budget + 6128 := Nat.le_refl _
  have h2 : c.rt.budget + 6128 + Execute.SegRun.workerFrame ≤ c.Sw := by omega
  have h3 : c.rt.budget + 6128 + Execute.SegRun.workerFrame + drainFrame + 232 ≤ (c.rt.budget + 5896) + Execute.WalkMem.walkFrame := by omega
  have h4 : (c.rt.budget + 5896) + segRunFrame + Execute.ExecOnce.frameSize + 672 ≤ c.Te := by omega
  have henv := envLookup_once hvar hget hc.profile hst hc.contracts h1 h3
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hw.pre
  rcases hrun with ⟨m1, y, es, hser, rfl⟩ | ⟨e, hf, rfl⟩
  · obtain ⟨C, hC1, hC2⟩ := callees_one (serialExec (Block := Unit) p y es) ⟨y.2.2.toList⟩
    obtain ⟨Stp, hS, hs⟩ := named_stops (P := fun Stp ↦ ExecuteWithShared Stp (vocab c σ m2) (callRepr.only (· = p)) C (pagedReprOf Unit PagesOf) c.rt c.Te c.x (coreWrites c σ M t m2) σ (asRate m2)) (fun Et Ep hN ↦
      ExecuteWith.execute_with_spec hkw (hC2 c.x) (once_fits_pages (Block := Unit) (Sl := c.rt.budget) hpl hps hkm c1 c2 c3 hst hld ha.made hc.valid hser (pagesOf_each hc.valid ha.made hser) hc.fits hc.contracts hc.library henv h1 h2 h3 _ hN) h4) hC
    refine (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) (hS σ _ p bl m ⟨a1, a2, a3, ⟨{ a4.1 with }, a4.2⟩, a5, a6, a7⟩)).mono fun st ⟨h, hr⟩ ↦ h.elim (fun ⟨b1, b2, b3⟩ ↦ .inl ⟨⟨b1, b2⟩, C, _, hC1 _ _ _, b3⟩) fun h ↦ .inr (hs st hr h)
  · obtain ⟨Stp, hS, hs⟩ := named_stops (P := fun Stp ↦ ExecuteWithShared Stp (vocab c σ m2) (callRepr.only (· = p)) (faultCallees e) (faultRepr Unit) c.rt c.Te c.x (coreWrites c σ M t m2) σ (asRate m2)) (fun Et Ep hN ↦
      ExecuteWith.execute_with_spec hkw (faultCallees_runs e c.x) (once_tied_fault_ends (Block := Unit) (Sl := c.rt.budget) hpl hps hkm c1 c2 c3 hst hld ha.made hc.valid hf hc.contracts hc.library henv h1 h2 h3 hc.fits _ hN) h4) hC
    refine (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) (hS σ _ p bl m ⟨a1, a2, a3, ⟨{ a4.1 with }, a4.2⟩, a5, a6, a7⟩)).mono fun st ⟨h, hr⟩ ↦ h.elim (fun ⟨b1, b2, b3⟩ ↦ .inl ⟨⟨b1, b2⟩, faultCallees e, _, rfl, b3⟩) fun h ↦ .inr (hs st hr h)

end

end ProverX64V3Clmul.Shim.ExecuteJoin

#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.executeWith_ends
