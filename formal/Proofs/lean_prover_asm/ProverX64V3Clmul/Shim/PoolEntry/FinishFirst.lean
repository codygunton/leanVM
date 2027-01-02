module

public import ProverX64V3Clmul.Runtime.FirstOutReturn
public import ProverX64V3Clmul.Pool.FinishCall.Finish
public import ProverX64V3Clmul.Runtime.StopAbort
public import ProverX64V3Clmul.Shim.PoolEntry.EntryStatement
import ProverAsm.Runtime.ClaimDrains
import ProverAsm.Runtime.X64.RustAlloc
import ProverAsm.Heavy
public meta import ProverX64V3Clmul.Pool.FinishCall.Finish
public meta import Bridge.ProverX64V3Clmul.Code.Execute.RowSetAppend
public meta import ProverX64V3Clmul.Runtime.StopAbort
public meta import ProverX64V3Clmul.Runtime.AllocAbort
public meta import ProverAsm.Runtime.X64.RustAlloc

/-!
# P.05: `finish` in `segments::run`, to its call of `RowSet::append` (x86-64)

**`P05FinishFirst`**: the clause of P.05 on `finish`, for one execution: from directive 3625 to the first arrival at the entry of `RowSet::append` outside the pool's dispatches. **`p05_finish_first`** proves it, from `finish_to_append_abort` at each host.
-/

namespace Wave0.Runtime

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Pool.FinishCall
open ProverX64V3Clmul.Trace.Append (AppendCallPre AppendCallSite rowSetAppendSym)

@[expose] public section

/-- **The functions that `finish` runs** before its call of `RowSet::append`, but for `drain`: `segments::run`, the trampolines of its two passes, and the three that allocate. -/
def FinishBodies : List (List Directive) :=
  [ProverX64V3Clmul.Execute.SegmentsRun.code, ProverX64V3Clmul.Execute.ExecuteRunClosure02.code, ProverX64V3Clmul.Execute.FinishClosure2Closure0.code,
    ProverX64V3Clmul.Runtime.ReserveCore.code, ProverX64V3Clmul.Runtime.FinishGrowCore.code, ProverX64V3Clmul.Isa.RustcRustAlloc.code]

/-- **At the call of `RowSet::append`**: the two passes ran (`FixOut`, `CntOut`), the lists are joined (`CalledAl`), and the state has the precondition of the call and its site (`AppendCallPre`, `AppendCallSite`). `k` is the place of `segments::run`. -/
def FinishAtAppend [Host] (rt : Runtime) (F : FinG) (k : Nat) (st : MachineState) : Prop :=
  st.pc = Kraken.label! rowSetAppendSym ∧
    ∃ (σ1 : RtState) (l1 : Nat → BitVec 64 × Nat) (m1 : DataMem) (σ2 : RtState) (l2 : Nat → BitVec 64 × Nat) (m2 : DataMem) (b : BitVec 64) (σ' : RtState) (pp : BitVec 64),
      F.FixOut rt σ1 l1 m1 ∧ (F.CntOut rt σ1 l1 m1 σ2 l2 m2 b ∧ F.SameLines l2) ∧ F.CalledAl k rt σ2 l2 m2 σ' pp st.data ∧
        AppendCallPre rt F.Sap F.Sw F.Sd (F.callG m2 l2 σ' pp) st.data ∧ AppendCallSite rt F.Sap F.Sw F.Sd (F.callG m2 l2 σ' pp) st.data

/-- **`finish` to its call of `RowSet::append`** in one execution `r` that is at directive 3625 of `segments::run` at the place `i`, with the memory `F.d` and the lists of the segments there (`FinPre`, `FixPre`, `CntPre`, `SrcPcs`): `r` comes to the entry of `RowSet::append` in a state with `FinishAtAppend`, or it is at a failed allocation;
only where the lanes' list does not fit (`¬ F.LanesFit`), at an allocation failure's entry (`FailStop`). Each place before, from `i` on, at that entry is inside a dispatch of the pool (`InDispatch`).

**Premises on the code and the library**: the functions that run are placed, and `RowSet::append` too; the C library answers as its contracts say (`LibraryAnswers`); the linkage table's entry of `__tls_get_addr` does not pass the entry of `RowSet::append` (`StubOff`).
No contract of a function of the program is a premise, but those in `RuntimeContracts`, of which `drain`'s is used. The stacks: `F.Sd` of a worker's, `F.Sr` of `reserve`'s call, `F.Sa` of the allocation's, `F.Sm` of `memcpy`'s. -/
def P05FinishFirst [Host] (rt : Runtime) (S Sw : Nat) (tb cell : BitVec 64) (off : Nat) : Prop :=
  BodiesPlaced (ProverX64V3Clmul.Pool.ParallelDrain.code :: ProverX64V3Clmul.Execute.RowSetAppend.code :: FinishBodies) → RuntimeContracts rt S Sw tb cell off → LibraryAnswers rt rt.budget tb → StubOff (Kraken.label! rowSetAppendSym) →
  ∀ (F : FinG) (sb : BitVec 64 → Prop) (rs : BitVec 64) (k : Nat), F.tbs 0 = tb → F.cell = cell → F.off = off → Placed ProverX64V3Clmul.Execute.SegmentsRun.code k →
    S ≤ F.Sd → F.Sd ≤ Sw → 208 ≤ F.Sd → rt.budget + 128 ≤ F.Sr → rt.budget ≤ F.Sm → rt.budget + 16 ≤ F.Sa → F.FinPre rt → F.FixPre sb → F.CntPre rs → F.SrcPcs →
    ∀ r : Nat → MachineState, Trace r → (r 0).data.fsBase = Host.tp → ∀ i, (r i).pc = Host.addrOf (k + 3625) → reg (r i).data .rsp = F.R → (r i).data.df = false → (r i).data.dmem = F.d →
      FirstBack rt S Sw cell off r i (Kraken.label! rowSetAppendSym) fun st ↦ ProverX64V3Clmul.Runtime.FailStop (¬ F.LanesFit) st ∨ FinishAtAppend rt F k st

end

host_same ProverX64V3Clmul.Runtime.FailStop FinG.CalledAl FinishAtAppend

private theorem bodies_apart : (FinishBodies.all fun F ↦ apart F ProverX64V3Clmul.Pool.ParallelDrain.code) = true := by heavy_decide

private theorem append_apart : ((ProverX64V3Clmul.Pool.ParallelDrain.code :: FinishBodies).all fun F ↦ apart F ProverX64V3Clmul.Execute.RowSetAppend.code) = true := by heavy_decide

private theorem append_site : siteOk ProverX64V3Clmul.Execute.RowSetAppend.code 0 = true := by heavy_decide

private theorem append_one : ∃ i, ProverX64V3Clmul.Execute.RowSetAppend.code[1]? = some (.instr i) := by
  have h : (match ProverX64V3Clmul.Execute.RowSetAppend.code[1]? with | some (.instr _) => true | _ => false) = true := by heavy_decide
  split at h
  · next i hi => exact ⟨i, hi⟩
  · cases h

private theorem append_zero : ProverX64V3Clmul.Execute.RowSetAppend.code[0]? = some (.label rowSetAppendSym) := by
  have h : (match ProverX64V3Clmul.Execute.RowSetAppend.code[0]? with | some (Kraken.Directive.label l) => l == rowSetAppendSym | _ => false) = true := by heavy_decide
  split at h
  · next l hl => rw [hl, eq_of_beq h]
  · cases h

public section

/-- **The entry of `RowSet::append` is in none of the functions that `finish` runs before it**, and no entry of the library. -/
theorem backOff_append [Host] {k : Nat} (h : Placed ProverX64V3Clmul.Execute.RowSetAppend.code k) : BackOff (ProverX64V3Clmul.Pool.ParallelDrain.code :: FinishBodies) (Kraken.label! rowSetAppendSym) := by
  have e : Kraken.label! rowSetAppendSym = Host.addrOf (k + 0) := h.label append_zero
  rw [e]
  obtain ⟨_, h1⟩ := append_one
  exact ⟨fun G hG _ hj ↦ off_site (offOk_mk (List.all_eq_true.1 append_apart G hG) append_site (Nat.le_refl _)) hj h, label_noLib h append_zero h1⟩

/-- **The clause holds.** -/
theorem p05_finish_first [H : Host] {rt : Runtime} {S Sw : Nat} {tb cell : BitVec 64} {off : Nat} : P05FinishFirst rt S Sw tb cell off := by
  intro hb C L hs F sb rs k _ hc ho hk h1 h2 h208 hr1 hm1 ha1 hF hx hcn hpcs r hr hbase i hpc hsp hdf hmem
  have hb' : BodiesPlaced (ProverX64V3Clmul.Pool.ParallelDrain.code :: FinishBodies) := fun c hc ↦ hb c (by
    rcases List.mem_cons.1 hc with rfl | hc
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc))
  obtain ⟨_, hap⟩ := hb ProverX64V3Clmul.Execute.RowSetAppend.code (by simp)
  obtain ⟨kd, hkd⟩ := hb ProverX64V3Clmul.Pool.ParallelDrain.code (by simp)
  have hO := backOff_append hap
  refine firstAtWorld (E := fun H' ↦ @Placed H' ProverX64V3Clmul.Execute.SegmentsRun.code k) hr hbase hb' bodies_apart C L hO hs hk
    (fun l ↦ standHost_body hkd (hO.code _ (List.mem_cons_of_mem _ (by simp [FinishBodies])) k hk) (List.all_eq_true.1 bodies_apart _ (by simp [FinishBodies])) hk) fun H' W hk' ↦ ?_
  have pl : ∀ {c}, c ∈ FinishBodies → ∃ k, @Placed H' c k := fun hc ↦ W.code _ hc
  have hbud : rt.budget ≤ S := C.1.1.1
  have hl : @instLabelsOfHost H = @instLabelsOfHost H' := W.same.labels.symm
  obtain ⟨_, p2⟩ := pl (c := ProverX64V3Clmul.Execute.ExecuteRunClosure02.code) (by simp [FinishBodies])
  obtain ⟨_, p3⟩ := pl (c := ProverX64V3Clmul.Execute.FinishClosure2Closure0.code) (by simp [FinishBodies])
  obtain ⟨_, p4⟩ := pl (c := ProverX64V3Clmul.Runtime.ReserveCore.code) (by simp [FinishBodies])
  obtain ⟨_, p5⟩ := pl (c := ProverX64V3Clmul.Runtime.FinishGrowCore.code) (by simp [FinishBodies])
  obtain ⟨_, p6⟩ := pl (c := ProverX64V3Clmul.Isa.RustcRustAlloc.code) (by simp [FinishBodies])
  have hd := W.drain F.Sd h1 h2
  rw [← hc, ← ho] at hd
  have X := W.library
  have run := @finish_to_append_abort H' _ _ _ rt F sb rs hk' p2 p3 (@DrainSpecMachine.claims H' _ _ _ _ hd) h208 (by omega)
    (ProverX64V3Clmul.Runtime.reserve_core_if (H := F.LanesFit) p4 p5 X.malloc X.realloc hr1 (by decide) (by decide) (by decide) (by decide) fun h _ hn ↦ hn h)
    (MemcpySpec.up X.memcpy hm1) (@ProverAsm.Runtime.X64.RustAlloc.rust_alloc_spec H' _ p6 _ _ _ (MallocSpec.up X.malloc (by omega)) X.memalign ha1)
    (by rw [← hl]; exact hF) (by rw [← hl]; exact hx) (by rw [← hl]; exact hcn) hpcs (st := r i) (by rw [hpc, W.same.addr]) hsp hdf hmem
  rw [ProverX64V3Clmul.Runtime.FailStop.hostSame _ _ W.same] at run
  refine run.mono fun st h ↦ h.imp_right fun h ↦ ?_
  have h' : @FinishAtAppend H' rt F k st := h
  rwa [FinishAtAppend.hostSame _ _ W.same] at h'

end

end Wave0.Runtime

#guard_axioms Wave0.Runtime.p05_finish_first
