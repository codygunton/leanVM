import ProverX64V3Clmul.Runtime.Witness.Joint.AfterJoin
import ProverX64V3Clmul.Execute.SegRun.Top.FinishEntryTarget
import ProverX64V3Clmul.Execute.SegRun.Top.FinishPublishedTarget

/-!
# C6.02 and C6.09: the premises on the host

`RealFinishEntry` starts at the join of the segment workers (2131), `FinishPublished` at `finish` (3625). Their premises are of two sorts: the host's (placed code, the library's contracts, the stacks), and those on the state in the call of
`segments::run`. Here the first hold together, on `ColdLib.host2` (`AfterJoin.lean`).

**No pre-state is shown.** No theorem here says that a state inside `segments::run` meets the other premises (`AtRan`, `AtFin`, `AtSite`, `EntryFacts`, `EntryPre` and the model's run). The recorded runs of the prover are checked for them
(`Runtime/RealRun/Rows`), which is no proof.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Statement.X64 ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Execute.SegRun.Top

attribute [local instance high] instLabelsOfHost

/-- **C6.02: the premises on the host hold together**, with 8000 bytes for `segments::run` (`c.S`) and 9536 for a claim (`P.Sd`). No pre-state is shown. -/
theorem c602_host_joint : ∃ (_ : Host) (rt : Runtime) (k Sd : Nat) (z : StackParts),
    MergeLib rt (8000 + WalkMem.walkFrame) ∧ NativeRustcX64.Placed SegmentsRun.code k ∧ z.Fit (8000 + WalkMem.walkFrame) Sd := by
  obtain ⟨_, k, h, hp, -⟩ := p07_ends_joint
  exact ⟨_, _, k, 9536, ⟨10688, 10688, 10688, 10456, 10456⟩, h, hp, ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩⟩

/-- **C6.09: the premises on the host hold together**, with the same stacks. `tb` is the dispatcher's thread pointer (`P.tbs 0`). No pre-state is shown. -/
theorem c609_host_joint : ∃ (_ : Host) (rt : Runtime) (k kt kc ka kd ks kk ko kr kg kE kR kF Sd Sf : Nat) (tb cell : BitVec 64) (off : Nat) (z : StackParts),
    NativeRustcX64.Placed SegmentsRun.code k ∧ NativeRustcX64.Placed ExecuteRunClosure02.code kt ∧ NativeRustcX64.Placed FinishClosure2Closure0.code kc ∧
      NativeRustcX64.Placed RowSetAppend.code ka ∧ NativeRustcX64.Placed TraceRowsClosure0.code kd ∧ NativeRustcX64.Placed TraceRowsClosure03.code ks ∧
      NativeRustcX64.Placed TraceRowsClosure02.code kk ∧ NativeRustcX64.Placed DropGlue.RunVec2.oCode ko ∧ NativeRustcX64.Placed DropGlue.RowSet.rsCode kr ∧
      NativeRustcX64.Placed DropGlue.Seg.sCode kg ∧ NativeRustcX64.Placed SegmentsEventGrowOne.code kE ∧ NativeRustcX64.Placed ReserveCore.code kR ∧
      NativeRustcX64.Placed FinishGrowCore.code kF ∧ z.Fit (8000 + WalkMem.walkFrame) Sd ∧ ClaimDrains rt Sd cell off ∧ 208 ≤ Sd ∧ rt.budget ≤ Sd ∧ Sd + 128 ≤ z.Sr ∧
      MemcpySpec rt z.Sm ∧ RustAllocSpec rt z.Sa ∧ MallocSpec rt Sd ∧ ReallocSpec rt Sd ∧ TlsGetAddrSpec rt z.Sap tb ∧ PltJmp "__tls_get_addr" ∧ FreeSpec rt z.Sap ∧
      FreeSpec rt Sf ∧ Sf + 80 ≤ z.Sap := by
  obtain ⟨_, Sw, k, tb, off, -, h, hx, hs, hR, -, hw⟩ := after_join
  obtain ⟨⟨_, f1⟩, ⟨_, f2⟩, ⟨_, f3⟩, ⟨_, f4⟩, ⟨_, f5⟩, ⟨_, f6⟩, ⟨_, f7⟩, ⟨_, f8⟩, ⟨_, f9⟩, ⟨_, f10⟩, ⟨_, f11⟩, ⟨_, f12⟩⟩ := h.finish hx
  have F : FinishCalls (wrt 1312) (8000 + WalkMem.walkFrame) (7440 + SegRun.workerFrame) tb (tb + addrOf workerIdDtpoffLabel) off :=
    .of_contracts hR (h.finish hx) h.merge.rustAlloc (by decide) hw (by decide) (by decide)
  exact ⟨_, wrt 1312, k, _, _, _, _, _, _, _, _, _, _, _, _, 7440 + SegRun.workerFrame, 7440 + SegRun.workerFrame, tb, _, off, ⟨10688, 10688, 10688, 10456, 10456⟩,
    hs, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩, F.drain.claims, F.h208, F.budget, by decide,
    F.memcpy.up (by decide), F.alloc, F.malloc, F.realloc, F.tlsGet.up (by decide), F.plt, F.free.up (by decide), F.free, by decide⟩

#guard_axioms c602_host_joint
#guard_axioms c609_host_joint

end ProverX64V3Clmul.Runtime.Witness.Joint
