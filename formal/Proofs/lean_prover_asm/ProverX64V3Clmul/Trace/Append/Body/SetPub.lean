module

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
with two threads or more `PoolWay` at the job's runtime there; or a stop. `TOPOLOGY`'s bytes are among the bytes the resize keeps
(`setKr`, from `PubEntry.pubK`, not `IN_TASK` by `PubPre.itStatics`), so they are the entry's (`PubPre.topo`).
-/

namespace ProverX64V3Clmul.Trace.Append.Body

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
  have hp := pubSeg_placed hcode
  have h' := h
  obtain ⟨hpc, hc, cp, dp, dJ, hs, -, hkJ, -, -, ⟨n, hn, -⟩, hrsp, hdf, -, hr12, -⟩ := h'
  have hpc0 : st.pc = Host.addrOf (K0 + b305Offset + 12) := by
    rw [hpc, show K0 + b271Offset + 215 = K0 + b305Offset + 12 by rw [← setJob_eq]; omega]
  obtain ⟨perf, eff, hperf, heff, hT, hT1⟩ := TopologyAt.counts htopo
  have hitLow' : ∀ i < 1, ¬ low X.F S (X.tls + BitVec.ofNat 64 i) := fun i hi ↦ by
    obtain rfl : i = 0 := by omega
    rw [add_ofNat_zero]
    exact hitLow
  have hitTopo' : Apart X.tls 1 (addrOf topologyLabel) topoBytes :=
    apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ by
      have e := eq_of_inRange_one hin
      exact hitTopo (e ▸ .inl (inRange_off0 hi (by decide)))
  let env : Env := { Env.ofMachine st.data [(X.F - 8#64, 176), (X.tls, 1), (addrOf topologyLabel, topoBytes)]
    with roRegions := [2] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨fun i hi ↦ hkJ _ (hs.rs.lowOk _ (frame_low hF hi)).1, hF.noWrap⟩,
      ⟨hit.1, X.tls.isLt⟩, ⟨TopologyAt.mapped htopo, htNw⟩, trivial⟩ ?_
    intro r r' b b' m m' hr hne h1 h2
    have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have hr3' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    have hr01 : r = 0 ∨ r = 1 := by
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    rcases hr01 with rfl | rfl <;> cases h1
    · rcases (show r' = 1 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact frame_apart hF (by decide) hitLow'
      · exact frame_apart hF (by decide) htopoLow
    · rcases (show r' = 0 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact apart_symm (frame_apart hF (by decide) hitLow')
      · exact hitTopo'
  have hm0 : Match env pubS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
    · show reg st.data .rsp = X.F - 8#64 + BitVec.ofInt 64 8
      rw [hrsp, fb_add8]
    · show reg st.data .r12 = X.tls + BitVec.ofInt 64 0
      rw [hr12, add_ofInt_zero]
  have hL1 : env.load 1 0 1 = BitVec.ofNat 64 0 :=
    eval_load (by show WordAt st.data.dmem (X.tls + BitVec.ofNat 64 0) 1 0; rw [add_ofNat_zero]; exact hit)
  have hL2 : env.load 2 16 4 = BitVec.ofNat 64 0 :=
    eval_load (by show WordAt st.data.dmem (addrOf topologyLabel + BitVec.ofNat 64 16) 4 0
                  exact TopologyAt.once htopo)
  have hLp : env.load 2 0 8 = BitVec.ofNat 64 perf :=
    eval_load (by show WordAt st.data.dmem (addrOf topologyLabel + BitVec.ofNat 64 0) 8 perf
                  rw [add_ofNat_zero]; exact hperf)
  have hLe : env.load 2 8 8 = BitVec.ofNat 64 eff :=
    eval_load (by show WordAt st.data.dmem (addrOf topologyLabel + BitVec.ofNat 64 8) 8 eff
                  exact heff)
  have c_it : ((SBool.cmp .eq .W8 (.load 1 0 1) (.lit 0)).not).eval env = false := by
    show (!CmpOp.apply .eq .W8 (env.load 1 0 1) (BitVec.ofNat 64 0)) = false
    rw [hL1]; decide
  have c_topo : ((SBool.cmp .eq .W32 (.bin .and .W32 (.load 2 16 4) (.load 2 16 4)) (.lit 0)).not).eval env =
      false := by
    show (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (env.load 2 16 4) (env.load 2 16 4))
      (BitVec.ofNat 64 0)) = false
    rw [hL2]; decide
  -- The task count: the frame's word at `F + 24`.
  have hn64 : n < 2 ^ 64 := hn.2 ▸ wordOf_lt_pow st.data.dmem (slot X.F 24) 8
  have c_n : (SBool.cmp .ult .W64 (.load 0 32 8) (.lit 2)).eval env = decide (n < 2) := by
    show CmpOp.apply .ult .W64 (env.load 0 32 8) (BitVec.ofNat 64 2) = _
    rw [frame_load (o := 24) rfl rfl hn, ult_apply hn64 (by decide)]
  have c_T : ((SBool.cmp .ult .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1)).or
      (SBool.cmp .eq .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1))).eval env =
      decide (T ≤ 1) := by
    show (CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (env.load 2 8 8) (env.load 2 0 8)) (BitVec.ofNat 64 1) ||
      CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (env.load 2 8 8) (env.load 2 0 8)) (BitVec.ofNat 64 1)) = _
    rw [hLe, hLp, add_ofNat_apply, ult_apply (by omega) (by decide), eq_apply (by omega) (by decide)]
    by_cases h1 : eff + perf < 1 <;> by_cases h2 : eff + perf = 1 <;> simp [h1, h2] <;> omega
  -- The memory after the walk: `IN_TASK` written, `1`; the task count's word kept.
  have post : ∀ {S' : SState} {st' : MachineState}, Match env S' st'.data → writesIn [1] S' = true →
      wroteAt 1 0 1 (.lit 1) S'.mem = true → S'.reg .rsp = some (.ptr 0 8) → S'.reg .r12 = some (.ptr 1 0) →
      S'.reg .r13 = some (.reg .r13) → S'.reg .r15 = some (.reg .r15) →
      SPubAt (K0 + b271Offset) rt S m0 K X σ st' ∧ WordAt st'.data.dmem (slot X.F 24) 8 n ∧
        Kept st.data.dmem st'.data.dmem ∧ SameOutside st.data.dmem st'.data.dmem (InRange X.tls 1) := by
    intro S' st' hm hwi wit hsp hs12 hs13 hs15
    replace wit := wroteAt_get wit
    have hsame : SameOutside st.data.dmem st'.data.dmem (InRange X.tls 1) :=
      fun q hq ↦ get?_of_unwritten hm hwf (rs := [1]) hwi fun r hr b sz hb hin ↦ by
        rw [List.mem_singleton] at hr
        subst hr
        cases hb
        exact hq hin
    refine ⟨⟨st, r15, h, hit, (hm.regs .rsp _ hsp).trans (fb_add8 X.F), hm.df.trans hdf,
      (hm.regs .r12 _ hs12).trans (add_ofInt_zero _), hm.regs .r13 _ hs13, hm.regs .r15 _ hs15, hm.kept_ro hwf,
      hsame, ?_⟩, hn.of_agree fun i hi ↦ hsame _ fun hin ↦ ?_, hm.kept_ro hwf, hsame⟩
    · have := wordAt1_of_bytesAt (hm.bytesAt_write (r := 1) rfl (o := 0) (n := 1) (by omega) wit)
        (by show (BitVec.ofNat 64 1).toNat < 256; decide)
      rw [add_ofNat_zero] at this
      exact this
    · rw [← eq_of_inRange_one hin] at hitLow
      exact hitLow (sJobW_low hF (.inr (inRange_off0 hi (by decide))))
  refine walk_then hp wSetPub hwf ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ hpc0 hm0
    ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_it] at hc1
    cases hc1
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_topo] at hc1
    cases hc1
  · rintro st' ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [c_n] at hc1
    obtain ⟨g, hn', hk', hs'⟩ := post hm' (by decide) (by decide) rfl rfl rfl rfl
    exact .done _ ⟨.inr ⟨hpc', .inl ⟨n, hn', of_decide_eq_true hc1⟩, g⟩, hk', hs'⟩
  · rintro st' ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [c_T] at hc1
    obtain ⟨g, -, hk', hs'⟩ := post hm' (by decide) (by decide) rfl rfl rfl rfl
    exact .done _ ⟨.inr ⟨hpc', .inr (by have := of_decide_eq_true hc1; omega), g⟩, hk', hs'⟩
  · rintro st' ⟨hm', ⟨hc1, hc2, -⟩, hpc'⟩
    rw [c_T] at hc1
    rw [c_n] at hc2
    obtain ⟨g, hn', hk', hs'⟩ := post hm' (by decide) (by decide) rfl rfl rfl rfl
    exact .done _ ⟨.inl ⟨hpc', ⟨n, hn', by have := of_decide_eq_false hc2; omega⟩,
      by have := of_decide_eq_false hc1; omega, g⟩, hk', hs'⟩

end

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {K0 : Nat} {m : MachineData}

/-- **From the `SET` table's tasks' end to its `IN_TASK` test and beyond** (x86-64): from `SetEndAt`, for a call with
`AppendCallSite`, the pinned code placed at `K0`, under `malloc`'s and `do_reserve_and_handle`'s contracts: the loop's end
(`LoopRt`, `TFrame`, `DoneAt` at the runtime `σT`); then the resize, the copy, the job's head and `IN_TASK`'s test, to the `SET`
table's inline path (`SInline`) or `POOL`'s test (`SPool`), for the resize's context `tblCtx C .set` at the tasks' end and the
job's runtime `σ`, with two threads or more `PoolWay` at `σ`; or a stop. -/
theorem set_end_pub (hcode : Placed code K0) (hmal : MallocSpec rt S)
    (hres : ReserveSpecFor coreReserveSym 24 8 true rt S) (h : AppendCallSite rt S Sw Sd C m) {m0 : MachineData}
    {σL : RtState} {l : Nat → BitVec 64 × Nat} {st : MachineState} (hE : SetEndAt K0 rt S C m m0 σL l st) :
    ∃ σT hv, LoopRt rt S m0 σL m0.dmem C.F (setK C) (fun _ ↦ False) [] σT hv st.data.dmem ∧
      TFrame .set (C.Q .set) C.F C.it C.sf hv ((C.Q .set).idx (C.Q .set).P 0)
        (C.start .set + (C.Q .set).rowsBefore (C.Q .set).P 0) st.data ∧
      DoneAt st.data.dmem hv.ptr (C.Q .set) (C.start .set) (C.Q .set).P 0 ∧
      Eventually (step1 Host.exe) (fun st' ↦ (∃ σ,
        (SInline K0 rt S m (setKr C m) (tblCtx C .set σT st.data.dmem) C.T σ st' ∨
          SPool K0 rt S m (setKr C m) (tblCtx C .set σT st.data.dmem) C.T σ st') ∧
        (2 ≤ C.T → PoolWay rt C m σ l st'.data.dmem)) ∨ AtStop st') st := by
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
  obtain ⟨σT, hv, hl, hfr, hdone, hw⟩ := set_end_words hcode hmal hres h hE
  refine ⟨σT, hv, hl, hfr, hdone, hw.bind fun st4 h4 ↦ ?_⟩
  rcases h4 with ⟨r15, σ, h4, hway, hit4, hown4⟩ | h4
  swap
  · exact .done _ (.inr h4)
  have htopo4 : TopologyAt C.T st4.data.dmem := TopologyAt.of_agree htopo0 fun i hi' ↦
    SJobAt.keepK h4 hF (g.keepLow _ (hK i hi')) (hK i hi')
  refine (set_pub_head hcode hF h4 hit4 htopo4 hpe.tlt hpub.topoNw hitLow (fun i hi' ↦ g.keepLow _ (hK i hi'))
    hitSt).mono fun st5 ⟨h5, hk5, hs5⟩ ↦ .inl ⟨σ, h5.symm, fun hT2 ↦ ?_⟩
  -- `PoolWay` after `IN_TASK`'s write: `IN_TASK` is not `σ`'s and is apart from the GOT slots.
  refine PoolWay.of_writeL h hT2 .set (hway hT2) hk5 hs5 fun q hq ↦ ?_
  have e : q = C.it := eq_of_inRange_one hq
  subst e
  exact ⟨.inr (.inr (.inl hii)), hown4, hfx.2.2.2.2⟩

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.set_pub_head
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.set_end_pub
