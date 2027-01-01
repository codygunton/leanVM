import ProverX64V3Clmul.Shim.ExecuteJoin.Texts
import ProverAsm.Contract.Prove.PublishCaller
import ProverX64V3Clmul.Execute.ExecOnce.CallEnds
import ProverX64V3Clmul.Execute.ExecOnce.ProgramPages
import ProverX64V3Clmul.Execute.ExecOnce.OnceFaultNarrow
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverX64V3Clmul.Execute.ExecOnce.EnvLookupOf
import ProverX64V3Clmul.Execute.ExecOnce.RestartAny
import ProverX64V3Clmul.Shim.ExecuteWith
import ProverAsm.Heavy

/-!
# `execute_with` in the call from `leanvm_prover_execute` (x86-64)

**`executeWith_ends`**: the piece `ExecuteWithEnds` holds. **`executeWith_ends_named`**: the same under the conditions on the system, with the narrower ends.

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

/-- A named stop inside a setup of a later call is one of the run from the earlier state. -/
private theorem namedStop_earlier {rt : Runtime} {tb : BitVec 64} {off kl : Nat} {W : MachineState → Prop} {s0 s1 st : MachineState} (h : NamedSetupStop rt tb off kl W s1 st) (hr : Runs Host.exe s0 s1) : NamedSetupStop rt tb off kl W s0 st :=
  h.imp (fun ⟨S, h1, h2, σ, h3, m, h4, h5, h6⟩ ↦ ⟨S, h1, h2, σ, h3, m, h4, hr.trans h5, h6⟩)
    fun ⟨S, h1, h2, σ, T, h3, m, h4, h5, h6⟩ ↦ ⟨S, h1, h2, σ, T, h3.earlier hr, m, h4, hr.trans h5, h6⟩

/-- **A stop inside a setup of a later call** is one of the run from the earlier state. -/
theorem setupStop_earlier {rt : Runtime} {tb : BitVec 64} {off : Nat} {s0 s1 st : MachineState} (h : SetupStopIn rt tb off s1 st) (hr : Runs Host.exe s0 s1) : SetupStopIn rt tb off s0 st := by
  have hst := SetupStopOf.runs h
  exact h.imp (fun ⟨S, h1, h2, σ, h3, m, h4, h5, h6⟩ ↦ ⟨S, h1, h2, σ, h3, m, h4, hr.trans h5, h6⟩)
    fun ⟨S, h1, h2, σ, T, h3, m, h4, h5, h6⟩ ↦ ⟨S, h1, h2, σ, T,
      h3.elim (fun ⟨rt', S', σ', T', m', a1, a2, a3, a4⟩ ↦ .inl ⟨rt', S', σ', T', m', a1, hr.trans a2, a3, a4⟩) fun hn ↦ absurd hst hn, m, h4, hr.trans h5, h6⟩

/-- **A pool that the call found set up is set up** at the call of `cpu::execute::execute`. -/
theorem pool_still {c : Call} {k : Nat} {σ : RtState} {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {p : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m2 : MachineData}
    (h : AtExecute c k σ M t p bl m2) (hu : PoolUninit m2.dmem) : PoolUninit c.m.dmem := by
  by_contra hn
  obtain ⟨_, _, hv, -⟩ := vocab_iff.1 h.memory.shared.1
  exact (hv.thr.2 hn).2 hu

/-- The start of a published run at the call, with a 1 in R9. -/
private theorem rate_start {c : Call} {k : Nat} {σ : RtState} {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {p : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m2 : MachineData}
    (h : AtExecute c k σ M t p bl m2) (hp : addrOf hrkPathError ≠ 0) : PublishStart c.rt c.tb c.off c.S c.x p bl 1 σ (shared c M t) (asRate m2) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _, h11, h12, h13⟩ := id h.args
  have I := h.memory.image
  exact publish_start (σs := c.σ) (ms := c.m) ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, rfl, h11, h12, h13⟩
    ⟨h.memory.shared, h.memory.inputs, h.memory.hole, ⟨I.link, I.file, { I.loader with }, { I.held with }⟩, h.memory.off, h.memory.live⟩
    ⟨h.places.progRes, fun b hb q hq hx ↦ (h.places.live b (h4 b hb) q hq).2.1 hx, h.places.pubProg, h.places.pubRes, h.places.pubGot⟩ (by omega) hp

/-- **`execute_with` at the call**, for the stops `E`: `hE` takes them from a contract for each pair of ends that the two setups have. -/
private theorem ends_of {E : Call → MachineState → MachineState → Prop} {P : Call → Prop}
    (hE : ∀ (c : Call), P c → ∀ {m2 : MachineData} {s0 : MachineState}, (PoolUninit m2.dmem → PoolUninit c.m.dmem) → Runs Host.exe c.start s0 → ∀ {Q : (MachineState → Prop) → Prop},
      (∀ Et Ep : MachineState → Prop, (PoolUninit m2.dmem → SetupsEnd Et Ep c.rt c.tb c.off) → Q fun st ↦ (AllocAbort st ∨ SetupStopOf Et Ep c.rt c.tb c.off s0 st) ∨ ¬ Runs Host.exe s0 st) →
      ∃ Stp, Q Stp ∧ ∀ st, Runs Host.exe s0 st → Stp st → AllocAbort st ∨ E c c.start st) : ExecuteWithEnds P E := by
  intro c k ke σ M t p bl m2 m run hl hc hP ha hw hrun hto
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
    obtain ⟨Stp, hS, hs⟩ := hE c hP (pool_still ha) hto (Q := fun Stp ↦ ExecuteWithShared Stp (vocab c σ m2) (callRepr.only (· = p)) C (pagedReprOf Unit PagesOf) c.rt c.Te c.x (coreWrites c σ M t m2) σ (asRate m2)) (fun Et Ep hN ↦
      ExecuteWith.execute_with_spec hkw (hC2 c.x) (once_fits_pages (Block := Unit) (Sl := c.rt.budget) hpl hps hkm c1 c2 c3 hst hld ha.made hc.valid hser (pagesOf_each hc.valid ha.made hser) hc.fits hc.contracts hc.library henv h1 h2 h3 _ hN) h4)
    refine (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) (hS σ _ p bl m ⟨a1, a2, a3, ⟨{ a4.1 with }, a4.2⟩, a5, a6, a7⟩)).mono fun st ⟨h, hr⟩ ↦ h.elim (fun ⟨b1, b2, b3⟩ ↦ .inl ⟨⟨b1, b2⟩, C, _, hC1 _ _ _, b3⟩) fun h ↦ .inr (hs st hr h)
  · obtain ⟨Stp, hS, hs⟩ := hE c hP (pool_still ha) hto (Q := fun Stp ↦ ExecuteWithShared Stp (vocab c σ m2) (callRepr.only (· = p)) (faultCallees e) (faultRepr Unit) c.rt c.Te c.x (coreWrites c σ M t m2) σ (asRate m2)) (fun Et Ep hN ↦
      ExecuteWith.execute_with_spec hkw (faultCallees_runs e c.x) (once_tied_fault_ends (Block := Unit) (Sl := c.rt.budget) hpl hps hkm c1 c2 c3 hst hld ha.made hc.valid hf hc.contracts hc.library henv h1 h2 h3 hc.fits _ hN) h4)
    refine (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) (hS σ _ p bl m ⟨a1, a2, a3, ⟨{ a4.1 with }, a4.2⟩, a5, a6, a7⟩)).mono fun st ⟨h, hr⟩ ↦ h.elim (fun ⟨b1, b2, b3⟩ ↦ .inl ⟨⟨b1, b2⟩, faultCallees e, _, rfl, b3⟩) fun h ↦ .inr (hs st hr h)

/-- **`execute_with` at the call from `cpu::execute::execute`**: it returns with the executor's result, or an allocation fails, or a setup of this call stops. -/
theorem executeWith_ends : ExecuteWithEnds (fun _ ↦ True) PoolEnd := ends_of fun _ _ _ _ hp hr _ h ↦
  have ⟨Stp, h1, h2⟩ := stops_by_pool h
  ⟨Stp, h1, fun st hs hst ↦ (h2 st hs hst).imp_right fun ⟨hu, h⟩ ↦ ⟨hp hu, setupStop_earlier h hr⟩⟩

/-- **The same under the conditions on the system**: a setup of this call stops at an end with a name of its own. -/
theorem executeWith_ends_named : ExecuteWithEnds SetupsSmall PoolEndNamed := ends_of fun c hP m2 s0 hp hr _ h ↦ by
  by_cases hu : PoolUninit m2.dmem
  · obtain ⟨kl, hC⟩ := hP (hp hu)
    have hC' : SetupConditions c.rt c.tb c.off kl StartRefused s0 := ⟨hC.system.later hr, hC.parts⟩
    exact ⟨_, h _ _ fun _ ↦ hC'.ends, fun st hs h ↦ (h.resolve_right fun hn ↦ hn hs).imp_right fun h ↦ ⟨hp hu, kl, namedStop_earlier (namedSetupStop_of h) hr⟩⟩
  · exact ⟨_, h (fun _ ↦ False) (fun _ ↦ False) fun h ↦ absurd h hu, fun st hs h ↦ (h.resolve_right fun hn ↦ hn hs).imp_right fun h ↦
      (h.elim (fun ⟨_, _, _, _, h⟩ ↦ h.1) fun ⟨_, _, _, _, _, h⟩ ↦ h.1).elim⟩

end

end ProverX64V3Clmul.Shim.ExecuteJoin

#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.executeWith_ends
#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.executeWith_ends_named
