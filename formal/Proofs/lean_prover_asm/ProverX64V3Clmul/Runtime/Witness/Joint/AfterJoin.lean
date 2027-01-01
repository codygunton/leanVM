import ProverX64V3Clmul.Runtime.Witness.Joint.ExecuteOnce
import ProverX64V3Clmul.Execute.SegRun.Top.FinishFrameOf
import ProverX64V3Clmul.Execute.SegRun.Top.MergeLibPlaced
import ProverX64V3Clmul.Execute.SegRun.Top.Serial.PassesAll
import ProverX64V3Clmul.Execute.SegRun.Top.FinCalls
import ProverX64V3Clmul.Runtime.GrowthAlloc
import ProverX64V3Clmul.Shim.P08.AppendStatement

/-!
# P.07 and P.08: the premises on the host of the theorems that start after the workers' join

`finishFrame` and `ran_ends` start at the join of the segment workers (2131), `p08AppendCountFixup` at `finish` (3625). Their premises are of two sorts: the host's (placed code, the
library's contracts, the stack), and those on the state in the call of `segments::run`. Here the first hold together, on `ColdLib.host2` (`Joint/ExecuteOnce.lean`):

- `p07_finish_joint` (`finishFrame`);
- `p07_ends_joint` (`ran_ends`);
- `p08_append_joint` (`p08AppendCountFixup`).

**No pre-state is shown.** No theorem here says that a state inside `segments::run` meets the other premises (`AtRan`, `AtFin`, `SiteIn`, `AtSite`, `EntryPre` and the model's run).
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Statement.X64 ProverAsm.Statement.RawVec
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced)
open ProverAsm.Witness.CallerCall
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Execute.SegRun.Top

attribute [local instance high] instLabelsOfHost

/-- The body at place `j` of the directory at place `i`. -/
private theorem body_at (i j : Nat) {F : List (String × Program)} {l : String} {B : Program} (hF : proverDirs[i]? = some F) (hB : F[j]? = some (l, B)) :
    B ∈ proverFunctions.map Prod.snd :=
  List.mem_map.2 ⟨(l, B), List.mem_flatten.2 ⟨F, List.mem_of_getElem? hF, List.mem_of_getElem? hB⟩, rfl⟩

/-- The merge's functions are among the statement's. -/
theorem mergeCode_sub : mergeCode ⊆ proverFunctions.map Prod.snd := by
  simp only [mergeCode, errorFormatCode, List.append_subset, List.cons_subset]
  exact ⟨⟨body_at 2 53 rfl rfl, body_at 2 54 rfl rfl, body_at 2 52 rfl rfl, body_at 2 55 rfl rfl, body_at 2 51 rfl rfl, body_at 2 1 rfl rfl, body_at 2 2 rfl rfl,
    body_at 2 3 rfl rfl, body_at 2 4 rfl rfl, body_at 2 0 rfl rfl, body_at 2 57 rfl rfl, body_at 2 33 rfl rfl, body_at 2 70 rfl rfl, body_at 2 76 rfl rfl,
    body_at 2 12 rfl rfl, body_at 4 42 rfl rfl, body_at 4 37 rfl rfl, body_at 10 47 rfl rfl, body_at 10 13 rfl rfl, body_at 11 30 rfl rfl, body_at 11 0 rfl rfl,
    body_at 2 6 rfl rfl, List.nil_subset _⟩, body_at 10 26 rfl rfl, body_at 10 24 rfl rfl, body_at 10 57 rfl rfl, body_at 10 46 rfl rfl, body_at 10 17 rfl rfl,
    body_at 10 18 rfl rfl, body_at 10 25 rfl rfl, body_at 10 20 rfl rfl, body_at 10 19 rfl rfl, body_at 10 21 rfl rfl, body_at 10 23 rfl rfl, body_at 10 22 rfl rfl,
    List.nil_subset _⟩

/-- **What the three examples share**: the code and the contracts on `host2`, for a runtime of 1312 bytes. -/
theorem after_join : ∃ (_ : Host) (Sw ks : Nat) (tb : BitVec 64) (off : Nat), ListPlaced ∧ SegRunPlaced ∧ ExtraPlaced ∧ NativeRustcX64.Placed SegmentsRun.code ks ∧
    RuntimeContracts (wrt 1312) 1312 Sw tb (tb + addrOf workerIdDtpoffLabel) off ∧ ProverX64V3Clmul.DispKit.LibDf (wrt 1312) 1312 tb off ∧ 7440 + SegRun.workerFrame ≤ Sw := by
  let _ : Host := ProverAsm.Witness.ColdLib.host2
  obtain ⟨_⟩ := ProverAsm.Witness.WarmProve.end_exists
  obtain ⟨kp, cd, Sw, P, -⟩ := call_premises shaped_shim
  obtain ⟨k, ks, ke, km, m1, y, es, E⟩ := exec_premises_of P
  exact ⟨_, Sw, ks, _, _, P.list, E.segCode, E.extra, E.seg, E.runtime, E.df, E.worker⟩

/-- **P.07 (`finishFrame`): the premises on the host hold together**, with 8000 bytes for `segments::run` (`c.S`). No pre-state is shown. -/
theorem p07_finish_joint : ∃ (_ : Host) (Sw ks : Nat) (tb : BitVec 64) (off : Nat),
    RuntimeContracts (wrt 1312) 1312 Sw tb (tb + addrOf workerIdDtpoffLabel) off ∧ 1312 ≤ 8000 ∧ PinnedCalleePlacement proverFunctions mergeCode ∧ ProverX64V3Clmul.DispKit.LibDf (wrt 1312) 1312 tb off ∧
      NativeRustcX64.Placed SegmentsRun.code ks := by
  obtain ⟨_, Sw, ks, tb, off, hl, -, -, hs, hR, hd, -⟩ := after_join
  exact ⟨_, Sw, ks, tb, off, hR, by decide, ⟨mergeCode_sub, hl⟩, hd, hs⟩

/-- **P.07 (`ran_ends`): the premises on the host hold together**, with 8000 bytes for `segments::run` (`c.S`). No pre-state is shown. -/
theorem p07_ends_joint : ∃ (_ : Host) (ks : Nat), MergeLib (wrt 1312) (8000 + WalkMem.walkFrame) ∧ NativeRustcX64.Placed SegmentsRun.code ks ∧
    DropGlue.GPow.GPowDropSpecH (wrt 1312) (8000 + WalkMem.walkFrame) := by
  obtain ⟨_, Sw, ks, tb, off, -, h, -, hs, hR, hd, -⟩ := after_join
  exact ⟨_, ks, mergeLib_placed hR (by decide) h.merge hd.bcmp, hs,
    Serial.gpowDropH_of (h _ (by simp only [segRunCode, List.mem_append, List.mem_cons, true_or, or_true])) hR.1 (by decide)⟩

/-- **P.08 (`p08AppendCountFixup`): the premises on the host hold together**, with 8000 bytes for `segments::run` (`c.S`) and 9536 for a claim (`P.Sd`). `tb` is the dispatcher's thread pointer
(`P.tbs 0`), `z` the callees' stacks. `H`: the states of the run before the dispatch are at most its steps; where it holds, the callees stop only at a failed allocation. No pre-state is shown. -/
theorem p08_append_joint (H : Prop) : ∃ (_ : Host) (rt : Runtime) (k kt kc ka kd ks kk ko kr kg Sd Sf : Nat) (tb cell : BitVec 64) (off : Nat) (z : StackParts),
    z.Fit (8000 + WalkMem.walkFrame) Sd ∧ NativeRustcX64.Placed SegmentsRun.code k ∧ NativeRustcX64.Placed ExecuteRunClosure02.code kt ∧
      NativeRustcX64.Placed FinishClosure2Closure0.code kc ∧ NativeRustcX64.Placed RowSetAppend.code ka ∧ NativeRustcX64.Placed TraceRowsClosure0.code kd ∧
      NativeRustcX64.Placed TraceRowsClosure03.code ks ∧ NativeRustcX64.Placed TraceRowsClosure02.code kk ∧ NativeRustcX64.Placed DropGlue.RunVec2.oCode ko ∧
      NativeRustcX64.Placed DropGlue.RowSet.rsCode kr ∧ NativeRustcX64.Placed DropGlue.Seg.sCode kg ∧
      ClaimDrains rt Sd cell off ∧ 208 ≤ Sd ∧ rt.budget ≤ Sd ∧
      ReserveStopFew (ProverX64V3Clmul.Runtime.FailStop (¬ H)) (fun n ↦ H → n < 2 ^ 52) coreReserveSym 200 8 rt z.Sr ∧ MemcpySpec rt z.Sm ∧ RustAllocSpec rt z.Sa ∧
      GrowOneStopFor (ProverX64V3Clmul.Runtime.FailStop (¬ H)) eventGrowOneSym 32 8 rt z.Sap ∧ MallocSpec rt z.Sap ∧
      ReserveStopFor (ProverX64V3Clmul.Runtime.FailStop (¬ H)) coreReserveSym 24 8 rt z.Sap ∧ TlsGetAddrSpec rt z.Sap tb ∧ PltJmp "__tls_get_addr" ∧ FreeSpec rt z.Sap ∧ FreeSpec rt Sf ∧ Sf + 80 ≤ z.Sap := by
  obtain ⟨_, Sw, k, tb, off, -, h, hx, hs, hR, -, hw⟩ := after_join
  obtain ⟨⟨_, f1⟩, ⟨_, f2⟩, ⟨_, f3⟩, ⟨_, f4⟩, ⟨_, f5⟩, ⟨_, f6⟩, ⟨_, f7⟩, ⟨_, f8⟩, ⟨_, f9⟩, ⟨_, f10⟩, ⟨_, f11⟩, ⟨_, f12⟩⟩ := h.finish hx
  have F : FinishCalls (wrt 1312) (8000 + WalkMem.walkFrame) (7440 + SegRun.workerFrame) tb (tb + addrOf workerIdDtpoffLabel) off :=
    .of_contracts hR (h.finish hx) h.merge.rustAlloc (by decide) hw (by decide) (by decide)
  refine ⟨_, wrt 1312, k, _, _, _, _, _, _, _, _, _, 7440 + SegRun.workerFrame, 7440 + SegRun.workerFrame, tb, _, off, ⟨10688, 10688, 10688, 10456, 10456⟩,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩, hs, f1, f2, f3, f4, f5, f6, f7, f8, f9, F.drain.claims, F.h208, F.budget,
    ProverX64V3Clmul.Runtime.reserve_core_if f11 f12 F.malloc F.realloc (by decide) (by decide) (by decide) (by decide) (by decide) (fun h _ hn ↦ hn h), F.memcpy.up (by decide), F.alloc,
    fun σ v m hm hf ↦ ((ProverX64V3Clmul.Runtime.event_abort f10 f12 F.malloc F.realloc (by decide)).stop σ v m hm hf).mono fun _ x ↦ x.imp_right .inl, F.malloc.up (by decide),
    fun σ v m hm hc hl ↦ (ProverX64V3Clmul.Runtime.reserve_core_few f11 f12 F.malloc F.realloc (by decide) (by decide) (by decide) (by decide) (by decide) σ v m hm hc hl).mono
      fun _ x ↦ x.imp_right .inl, F.tlsGet.up (by decide), F.plt, F.free.up (by decide), F.free, by decide⟩

#guard_axioms p07_finish_joint
#guard_axioms p07_ends_joint
#guard_axioms p08_append_joint

end ProverX64V3Clmul.Runtime.Witness.Joint
