module

public import ProverX64V3Clmul.Runtime.StopIn
public import Bridge.ProverAsm.Statement.Prove
public import ProverX64V3Clmul.Trace.Append.Body.SetJob
public import ProverX64V3Clmul.Trace.Append.Publish
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Trace.Append.Publish

/-!
# `IN_TASK`'s test at the `SET` table's job (x86-64)

`set_pub_head`: from the `SET` table's job's words (`SJobAt`, directive 215 of `setTab.seg`, block 305's directive 12,
`cmpb $0, (%r12)`), with `IN_TASK` (R12, `X.tls`) `0` and `TOPOLOGY` initialized (`TopologyAt T`), `RowSet::append` takes the
branch the code takes for a `0` flag (not `.LRowSetAppend_297`), sets `IN_TASK` to `1`, finds `TOPOLOGY`'s `Once` word `0` (not
`.LRowSetAppend_298`), and then, by the task count and the threads' count `T`, both as the code tests them:

- fewer than two tasks or threads: the inline path, `.LRowSetAppend_280` (`SInline`);
- else `POOL`'s test (block 305's directive 25, `movl POOL+8(%rip)`, `SPool`), the pooled path's opening.

Unlike the `MUL` table, the code tests the task count in the frame's word at `F + 24` (`cmpq $2, 24(%rsp)`), which the job's head
stored there (`SJobAt`), not in R15; R13 and R15 are kept. The memory changes only at `IN_TASK` (`SPubAt`). The walk is
`wSetPub` on `pubSeg` (the main branch's segment, blocks 305 to 315).

`set_end_pub`: from the `SET` table's tasks' end (`SetEndAt`), `set_end_words` and then `set_pub_head`: to `SInline` or `SPool`,
with two threads or more `PoolWayNew` at the job's runtime there; or a stop. `TOPOLOGY`'s bytes are among the bytes the resize keeps
(`setKr`, from `PubEntry.pubK`, not `IN_TASK` by `PubPre.itStatics`), so they are the entry's (`PubPre.topo`).
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open ProverX64V3Clmul.Runtime (AllocEnds ReserveStopFor GrowOneStopFor)
open ProverAsm.Statement (AtAllocFailure)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- The `SET` table's job (`.LRowSetAppend_254`) is the resize segment's directive 203 and block 305's first: `IN_TASK`'s test,
the segment's 215, is block 305's directive 12. -/
theorem setJob_eq : b271Offset + 203 = b305Offset := rfl

end

set_option Elab.async false

-- From `IN_TASK`'s test to `POOL`'s test (25) or out.
sym_walk wSetPub := run pubSeg (jumpTable pubSeg) [25] 12 pubS

@[expose] public section

section
variable [Host]

/-- **After `IN_TASK`'s test and set**, from the job's words at `s` (`SJobAt`, the runtime at `σ`, `IN_TASK` `0` there): RSP the
frame, R12 `IN_TASK`, R13 and R15 as at `s`; memory kept, and changed only at `IN_TASK`, now `1`. -/
def SPubAt (k : Nat) (rt : Runtime) (S : Nat) (m0 : MachineData) (K : BitVec 64 → Prop) (X : RCtx) (σ : RtState)
    (st : MachineState) : Prop :=
  ∃ (s : MachineState) (r15 : BitVec 64), SJobAt k rt S m0 K X r15 σ s ∧ WordAt s.data.dmem X.tls 1 0 ∧
    reg st.data .rsp = X.F ∧ st.data.df = false ∧ reg st.data .r12 = X.tls ∧ reg st.data .r13 = reg s.data .r13 ∧
    reg st.data .r15 = reg s.data .r15 ∧ Kept s.data.dmem st.data.dmem ∧
    SameOutside s.data.dmem st.data.dmem (InRange X.tls 1) ∧ WordAt st.data.dmem X.tls 1 1

/-- **At the `SET` table's `POOL` test** (block 305's directive 25, `movl POOL+8(%rip)`, the pooled path's opening): two tasks
(the frame's word at `F + 24`) and two threads at least. -/
def SPool (K0 : Nat) (rt : Runtime) (S : Nat) (m0 : MachineData) (K : BitVec 64 → Prop) (X : RCtx) (T : Nat) (σ : RtState)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (K0 + b305Offset + 25) ∧ (∃ n, WordAt st.data.dmem (slot X.F 24) 8 n ∧ 2 ≤ n) ∧ 2 ≤ T ∧
    SPubAt (K0 + b271Offset) rt S m0 K X σ st

/-- **At the `SET` table's inline path** (`.LRowSetAppend_280`): fewer than two tasks (the frame's word at `F + 24`) or
threads. -/
def SInline (K0 : Nat) (rt : Runtime) (S : Nat) (m0 : MachineData) (K : BitVec 64 → Prop) (X : RCtx) (T : Nat) (σ : RtState)
    (st : MachineState) : Prop :=
  st.pc = Kraken.label! ".LRowSetAppend_280" ∧ ((∃ n, WordAt st.data.dmem (slot X.F 24) 8 n ∧ n < 2) ∨ T < 2) ∧
    SPubAt (K0 + b271Offset) rt S m0 K X σ st

end

end

public section

section
variable [Host]

omit [Host] in
/-- The leaves of `IN_TASK`'s test pass `job_pub`'s check. -/
theorem setPub_check {Ls : List Leaf} (hw : run pubSeg (jumpTable pubSeg) [25] 12 pubS = some Ls) :
    ∀ lf ∈ Ls, PubCheck .r12 [.r13, .r15] 24 ".LRowSetAppend_280" 25 lf := by
  rw [wSetPub] at hw
  cases hw
  decide

/-- **`IN_TASK`'s test at the `SET` table's job** (x86-64): from `SJobAt` (directive 215), `IN_TASK` `0` and `TOPOLOGY`
initialized, to `POOL`'s test (`SPool`) or the inline path (`SInline`), memory kept and changed only at `IN_TASK`. No contract
is called. -/
theorem set_pub_head {K0 : Nat} (hcode : Placed code K0) {rt : Runtime} {S : Nat} {m0 : MachineData}
    {K : BitVec 64 → Prop} {X : RCtx} {T : Nat} {r15 : BitVec 64} {σ : RtState} (hF : FrameFit S X.F) {st : MachineState}
    (h : SJobAt (K0 + b271Offset) rt S m0 K X r15 σ st) (hit : WordAt st.data.dmem X.tls 1 0)
    (htopo : TopologyAt T st.data.dmem) (hT64 : T < 2 ^ 64) (htNw : NoWrap (addrOf topologyLabel) topoBytes)
    (hitLow : ¬ low X.F S X.tls) (htopoLow : ∀ i < topoBytes, ¬ low X.F S (addrOf topologyLabel + BitVec.ofNat 64 i))
    (hitTopo : ¬ Statics X.tls) :
    Eventually (step1 Host.exe) (fun st' ↦ (SPool K0 rt S m0 K X T σ st' ∨ SInline K0 rt S m0 K X T σ st') ∧
      Kept st.data.dmem st'.data.dmem ∧ SameOutside st.data.dmem st'.data.dmem (InRange X.tls 1)) st := by
  obtain ⟨hpc, hc, cp, dp, dJ, hs, -, hkJ, -, -, ⟨n, hn, -⟩, hrsp, hdf, -, hr12, -⟩ := id h
  have hpc0 : st.pc = Host.addrOf (K0 + b305Offset + 12) := by
    rw [hpc, show K0 + b271Offset + 215 = K0 + b305Offset + 12 by rw [← setJob_eq]; omega]
  refine (job_pub (o := 24) (ri := .r12) (rs := [.r13, .r15]) (lI := ".LRowSetAppend_280") (j := 25) (pubSeg_placed hcode)
    wSetPub (setPub_check wSetPub) (by omega) hF hpc0 (fun i hi ↦ hkJ _ (hs.rs.lowOk _ (frame_low hF hi)).1) hrsp hdf hr12 hit hn htopo
    hT64 htNw hitLow htopoLow hitTopo).mono fun st' ⟨hw, h1, h2, h3, hr, hk, hsm, h4, h5⟩ ↦ ⟨?_, hk, hsm⟩
  have g : SPubAt (K0 + b271Offset) rt S m0 K X σ st' := ⟨st, r15, h, hit, h1, h2, h3, hr .r13 (by simp), hr .r15 (by simp), hk,
    hsm, h4⟩
  exact hw.elim (fun ⟨e, hn2, hT2⟩ ↦ .inl ⟨e, ⟨n, h5, hn2⟩, hT2, g⟩)
    fun ⟨e, hlt⟩ ↦ .inr ⟨e, hlt.imp_left fun hn2 ↦ ⟨n, h5, hn2⟩, g⟩

end

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {K0 : Nat} {m : MachineData}

/-- **From the `SET` table's tasks' end to its `IN_TASK` test and beyond** (x86-64): from `SetEndAt`, for a call with
`AppendCallSite`, the pinned code placed at `K0`, under `malloc`'s and `do_reserve_and_handle`'s contracts: the loop's end
(`LoopRt`, `TFrame`, `DoneAt` at the runtime `σT`); then the resize, the copy, the job's head and `IN_TASK`'s test, to the `SET`
table's inline path (`SInline`) or `POOL`'s test (`SPool`), for the resize's context `tblCtx C .set` at the tasks' end and the
job's runtime `σ`, with two threads or more `PoolWayNew` at `σ`; or a stop. -/
theorem set_end_pub {Stp : MachineState → Prop} [AllocEnds Stp] (hcode : Placed code K0) (hmal : MallocSpec rt S)
    (hres : ReserveStopFor Stp coreReserveSym 24 8 rt S) (h : AppendCallSite rt S Sw Sd C m) {m0 : MachineData}
    {σL : RtState} {l : Nat → BitVec 64 × Nat} {st : MachineState} (hE : SetEndAt K0 rt S C m m0 σL l st) :
    ∃ σT hv, LoopRt rt S m0 σL m0.dmem C.F (setK C) (fun _ ↦ False) [] σT hv st.data.dmem ∧
      TFrame .set (C.Q .set) C.F C.it C.sf hv ((C.Q .set).idx (C.Q .set).P 0)
        (C.start .set + (C.Q .set).rowsBefore (C.Q .set).P 0) st.data ∧
      DoneAt st.data.dmem hv.ptr (C.Q .set) (C.start .set) (C.Q .set).P 0 ∧
      Eventually (step1 Host.exe) (fun st' ↦ (∃ σ,
        (SInline K0 rt S m (setKr C m) (tblCtx C .set σT st.data.dmem) C.T σ st' ∨
          SPool K0 rt S m (setKr C m) (tblCtx C .set σT st.data.dmem) C.T σ st') ∧
        (2 ≤ C.T → PoolWayNew rt C m σ l st'.data.dmem)) ∨ Stp st') st := by
  have hP := h.toAppendCallPre
  have hA := append_call_pre hP
  have hF : FrameFit S C.F := hP.frameFit
  have g : TabGap .set S C m m0 σL (setKr C m) := hE.2.2.2.2.2.1
  have hii : InRange C.it 1 C.it := by
    show (C.it - C.it).toNat < 1
    rw [BitVec.sub_self]
    decide
  have hfx := hP.fixed C.it (.inl (CallG.fixed_of (.inr (.inr (.inl hii)))))
  have hitLow : ¬ low C.F S C.it := fun hl ↦ hfx.2.2.2.1 (hP.low_scr hl)
  have hpe := hA.pub .set
  have hpub := hpe.pub
  have hitSt : ¬ Statics C.it := hpub.itStatics
  have htopo0 : TopologyAt C.T m.dmem := hpub.topo
  -- `TOPOLOGY`'s bytes: kept by the resize (`setKr`).
  have hK : ∀ i < topoBytes, setKr C m (addrOf topologyLabel + BitVec.ofNat 64 i) := fun i hi ↦
    ⟨hpe.pubK _ (.inl (.inl (inRange_off0 hi (by decide)))), fun hin ↦ by
      have e := eq_of_inRange_one hin
      exact hitSt (e ▸ .inl (inRange_off0 hi (by decide)))⟩
  obtain ⟨σT, hv, hl, hfr, hdone, hw⟩ := set_end_words (Stp := Stp) hcode hmal hres h hE
  refine ⟨σT, hv, hl, hfr, hdone, hw.bind fun st4 h4 ↦ ?_⟩
  rcases h4 with ⟨r15, σ, h4, hway, hit4, hown4⟩ | h4
  swap
  · exact .done _ (.inr h4)
  have htopo4 : TopologyAt C.T st4.data.dmem := TopologyAt.of_agree htopo0 fun i hi' ↦
    SJobAt.keepK h4 hF (g.keepLow _ (hK i hi')) (hK i hi')
  refine (set_pub_head hcode hF h4 hit4 htopo4 hpe.tlt hpub.topoNw hitLow (fun i hi' ↦ g.keepLow _ (hK i hi'))
    hitSt).mono fun st5 ⟨h5, hk5, hs5⟩ ↦ .inl ⟨σ, h5.symm, fun hT2 ↦ ?_⟩
  -- `PoolWayNew` after `IN_TASK`'s write: `IN_TASK` is not `σ`'s and is apart from the GOT slots.
  refine PoolWayNew.of_writeL h hT2 .set (hway hT2) hk5 hs5 fun q hq ↦ ?_
  have e : q = C.it := eq_of_inRange_one hq
  subst e
  exact ⟨.inr (.inr (.inl hii)), hown4, hfx.2.2.2.2⟩

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.set_pub_head
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.set_end_pub
