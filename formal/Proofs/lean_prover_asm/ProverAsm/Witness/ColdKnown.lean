module

public import ProverAsm.Witness.ColdRandom
public import ProverAsm.Witness.PoolLibrary
import ProverAsm.Heavy

/-!
# The premises of `publication_ends_known` at a first call, but one (x86-64)

**`cold_known`**: all premises of `publication_ends_known` but `hfew` and the replay hold together, with no premise: `EntryPremises` and `PoolLibrary`, on one host and one execution.

**Open**: `hfew`, that `TOPOLOGY` has fewer than `threadCap` threads each time that the execution is at the entry of `POOL`'s setup. It speaks of every state of the execution. No theorem follows `TOPOLOGY`'s bytes through all states of one, so it is not shown here, nor is it refuted.
-/

namespace ProverAsm.Witness.ColdCall

open NativeRustcX64 NativeRustc.ElfWitness ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Runtime.LibcWitness.Threads
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime.Spawn
open ProverAsm.Runtime.X64.PoolInit
open ProverAsm.Witness.EntryLoaded (wInput)
open ProverAsm.Witness.EntryProve (tbP)
open ProverAsm.Witness.ColdLib
open ProverX64V3Clmul.Execute.ExecOnce

public section

attribute [local instance high] instLabelsOfHost

/-- They are the premises of `publication_ends_known`, with `hfew` and the replay. -/
example [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R M : BitVec 64 → Prop} {tb eno : BitVec 64} {off Sw S Sc ke kp k ks kw Sp S0 k0 k1 kl St lib : Nat} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {T : Nat → MachineState} {V : Hrk.Seen}
    {At : Attrs} {Ks : PthreadKeys} {W : MachineState → Prop} (h : EntryPremises b x R M tb off Sw S Sc ke kp k ks kw t T eno V) (q : PoolLibrary b.rt Sp S0 k0 k1 kl St lib tb off At Ks W)
    (hfew : ∀ p N, (T p).pc = Kraken.label! poolInitLabel → TopologyAt N (T p).data.dmem → N < threadCap) := fun {Block szs secs p r v} (E : LayoutSecs szs secs p r v) ↦
  publication_ends_known (Block := Block) h.fits h.list h.more h.prove h.execution h.cpuProve h.link E h.exec h.objects h.library h.getenv h.claimStack h.workerStack h.callerStack h.legal h.kept h.valid (Nat.lt_of_le_of_lt h.rate.2 (by decide)) h.trace (by rw [h.entry]; exact h.legal.base) h.entry h.random h.mask
    h.tables hfew q.budget q.entry q.once q.loop q.pool q.spawn q.stack q.stack' q.malloc q.realloc q.memalign q.memcpy q.cxa q.tls q.plt

attribute [local instance high] host2

/-- **The premises of `publication_ends_known` but `hfew` and the replay hold together.** -/
theorem cold_known : ∃ b R M Sw S Sc ke kp k ks kw T Sp k0 k1 kl St, EntryPremises b wInput R M tbP (PlaceCells.startOf Place.All.cellsAt scratchDtpoffLabel) Sw S Sc ke kp k ks kw none T bumpW seenE ∧
    PoolLibrary b.rt Sp 0 k0 k1 kl St 0 tbP (PlaceCells.startOf Place.All.cellsAt scratchDtpoffLabel) refAttrs noKeys StartRefused := by
  obtain ⟨b, R, M, Sw, S, Sc, ke, kp, k, ks, kw, T, h, -, e, -⟩ := cold_entry (Sl := 0) (by decide)
  obtain ⟨Sp, k0, k1, kl, St, q⟩ := pool_library (Sl := 0) (by decide) (PlaceCells.startOf Place.All.cellsAt scratchDtpoffLabel)
  exact ⟨b, R, M, Sw, S, Sc, ke, kp, k, ks, kw, T, Sp, k0, k1, kl, St, h, e ▸ q⟩

end

#guard_axioms cold_known

end ProverAsm.Witness.ColdCall
