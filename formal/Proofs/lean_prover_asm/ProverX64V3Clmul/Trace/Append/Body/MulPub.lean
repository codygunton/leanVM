module

public import ProverX64V3Clmul.Trace.Append.Body.TabDrop
public import ProverX64V3Clmul.Trace.Append.Body.XLoop
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Trace.Append.Mul
public meta import ProverX64V3Clmul.Trace.Append.Publish

/-!
# `IN_TASK`'s test at the `MUL` table's job, after the `XOR` table's inline path (x86-64)

`mul_pub_head`: from the `MUL` table's job's words (`MJobW`, directive 214 of `mulTab.seg`, block 175's directive 11,
`cmpb $0, (%r12)`), with `IN_TASK` (R12, `X.tls`) `0` and `TOPOLOGY` initialized (`TopologyAt T`), `RowSet::append` takes the
branch the code takes for a `0` flag (not `.LBB507_189`), sets `IN_TASK` to `1`, finds `TOPOLOGY`'s `Once` word `0` (not
`.LBB507_190`), and then, by the task count (R15) and the threads' count `T`, both of them as the code tests them:

- fewer than two tasks or threads: the inline path, `.LBB507_172` (`MInline`);
- else `POOL`'s test (block 179, `movl POOL+8(%rip)`, `MPool`), the pooled path's opening. Its job and `drain` are not here.

The memory changes only at `IN_TASK` (`MPubAt`). The walk is `wMulPub` on `mulPubSeg` (blocks 175 to 179).

`mul_xdropped_pub`: from `.LBB507_105` after the `XOR` table's inline dispatch and frees (`AtXDropped`), the `MUL` table's tasks'
loop, resize, copy and job's words, then `mul_pub_head`: to `MInline` or `MPool`, or a stop. `IN_TASK`'s byte at 214 is the `0`
that the `XOR` table's inline path wrote (`AtXDropped.inTask`), kept by the write sets on the way:

- the tasks' loop (`LoopRt.same`): `IN_TASK` is off `low`, mapped at `.LBB507_105` and not the runtime's at `σL` (the `XOR` table's
  head's `EntrySince` and the two frees, `append_mulStart_at`);
- the resize and the copy (`AState.same`): off `low`, off the `MUL` table's header, and not fresh (not the runtime's at the
  loop's end, by `LoopRt.ownL`; mapped there; not in the old buffer, which was live at the entry, where `IN_TASK` was in no live
  block);
- the job's words (`MJobW`'s `SameOutside`): off `low`.

`TOPOLOGY`'s bytes are among the bytes the resize keeps (`mulKr`, from `PubEntry.pubK`, not `IN_TASK` by `PubPre.itStatics`), so
they are the entry's (`PubPre.topo`). This is the inline path's continuation; the pooled path (`drain`) is not here.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- The `MUL` table's job and the head of its publication: blocks 175 (`.LBB507_146`) to 179 (`POOL`'s test). -/
def mulPubSeg : List Directive := b175 ++ (b176 ++ (b177 ++ (b178 ++ b179)))

theorem mulPubSeg_in_code : mulPubSeg.IsInfixAt code b175Offset := by
  have h178 := isInfixAt_append_of' b178_in_code b178_next b179_in_code
  have h177 := isInfixAt_append_of' b177_in_code b177_next h178
  have h176 := isInfixAt_append_of' b176_in_code b176_next h177
  exact isInfixAt_append_of' b175_in_code b175_next h176

theorem mulPubSeg_placed [Host] {K : Nat} (hp : Placed code K) : Placed mulPubSeg (K + b175Offset) :=
  Placed.infix hp mulPubSeg_in_code (append_ne_nil (ne_nil_of_length b175_length (by decide)))

/-- The job (`.LBB507_146`) is the resize segment's directive 203 and block 175's first: `IN_TASK`'s test, the segment's 214, is
block 175's directive 11. -/
theorem mulJob_eq : b141Offset + 203 = b175Offset := rfl

end

set_option Elab.async false

-- From `IN_TASK`'s test to `POOL`'s test (24) or out.
sym_walk wMulPub := run mulPubSeg (jumpTable mulPubSeg) [24] 11 pubS

@[expose] public section

section
variable [Host]

/-- **After `IN_TASK`'s test and set**, from the job's words at `s` (`MJobW`, `IN_TASK` `0` there): RSP the frame, R12 `IN_TASK`,
R13 and R15 as at `s`; memory kept, and changed only at `IN_TASK`, now `1`. -/
def MPubAt (k : Nat) (rt : Runtime) (S : Nat) (m0 : MachineData) (K : BitVec 64 → Prop) (X : RCtx) (st : MachineState) :
    Prop :=
  ∃ s : MachineState, MJobW k rt S m0 K X s ∧ WordAt s.data.dmem X.tls 1 0 ∧
    reg st.data .rsp = X.F ∧ st.data.df = false ∧ reg st.data .r12 = X.tls ∧ reg st.data .r13 = reg s.data .r13 ∧
    reg st.data .r15 = reg s.data .r15 ∧ Kept s.data.dmem st.data.dmem ∧
    SameOutside s.data.dmem st.data.dmem (InRange X.tls 1) ∧ WordAt st.data.dmem X.tls 1 1

/-- **At a table's `POOL` test** (directive 24 of the segment at `kP` that `IN_TASK`'s test is in): two tasks (R15) and two threads at
least; the job's words written by the resize's segment at `kR` (`MPubAt`). -/
def TabPool (kP kR : Nat) (rt : Runtime) (S : Nat) (m0 : MachineData) (K : BitVec 64 → Prop) (X : RCtx) (T : Nat)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (kP + 24) ∧ 2 ≤ (reg st.data .r15).toNat ∧ 2 ≤ T ∧ MPubAt kR rt S m0 K X st

/-- **At a table's inline path** (the label `lI`): fewer than two tasks (R15) or threads. -/
def TabInline (lI : Label) (kR : Nat) (rt : Runtime) (S : Nat) (m0 : MachineData) (K : BitVec 64 → Prop) (X : RCtx) (T : Nat)
    (st : MachineState) : Prop :=
  st.pc = Kraken.label! lI ∧ ((reg st.data .r15).toNat < 2 ∨ T < 2) ∧ MPubAt kR rt S m0 K X st

/-- **At `POOL`'s test** (block 179, `movl POOL+8(%rip)`, the pooled path's opening): two tasks (R15) and two threads at least. -/
def MPool (K0 : Nat) (rt : Runtime) (S : Nat) (m0 : MachineData) (K : BitVec 64 → Prop) (X : RCtx) (T : Nat)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (K0 + b175Offset + 24) ∧ 2 ≤ (reg st.data .r15).toNat ∧ 2 ≤ T ∧
    MPubAt (K0 + b141Offset) rt S m0 K X st

/-- **The `MUL` table's tasks' loop's end, for what follows the resize**, the runtime `σT` and memory `dT` there: the loop
(`LoopRt`) from the machine `m0` at `.LBB507_105` and the runtime `σL` there; the tasks' `Vec` `hv`, its words at `F + 56`,
`F + 64`, `F + 72` and its entries (`TFrame`'s, `DoneAt`); `MulGap` at `m0`, `σL`; `IN_TASK` not the runtime's at `σL`, mapped at
`m0`; the frame's words that the table's end reads (`TFrame`'s: `IN_TASK`'s address at `F + 8`, the `RowSet` at `F + 80`, `end`
at `F + 16`, the parts at `F + 88`); the table's `RowSet` words at `m0` as at the entry; with two threads or more, `PoolWay` at
`σL`, `m0` for the workers' lines `l`, none of them the `RowSet`'s blocks (`PoolWay.of_loop` carries it to `σT`, `dT`); the
parts' end at `F + 128` and their count at `F + 152`. `MLoopEndAt`: for the given `m0`, `σL`, `hv` and `l`; `MLoopEnd`: the
entry's lines `C.lines`. -/
def MLoopEndAt (rt : Runtime) (S : Nat) (C : CallG) (m : MachineData) (σT : RtState) (dT : DataMem) (m0 : MachineData)
    (σL : RtState) (hv : VecHdr) (l : Nat → BitVec 64 × Nat) : Prop :=
  LoopRt rt S m0 σL m0.dmem C.F (mulK C) (fun _ ↦ False) [] σT hv dT ∧
    (C.Q .mul).idx (C.Q .mul).P 0 ≤ hv.cap.toNat ∧ WordAt dT (slot C.F 64) 8 hv.ptr.toNat ∧
    WordAt dT (slot C.F 72) 8 ((C.Q .mul).idx (C.Q .mul).P 0) ∧
    DoneAt dT hv.ptr (C.Q .mul) (C.start .mul) (C.Q .mul).P 0 ∧
    MulGap S C m m0 σL (mulKr C m) ∧ ¬ σL.own C.it ∧ (m0.dmem.get? C.it).isSome ∧
    WordAt dT (slot C.F 8) 8 C.it.toNat ∧ WordAt dT (slot C.F 80) 8 C.sf.toNat ∧
    WordAt dT (slot C.F 16) 8 (C.start .mul + (C.Q .mul).rowsBefore (C.Q .mul).P 0) ∧
    WordAt dT (slot C.F 88) 8 (C.Q .mul).pp.toNat ∧ (∀ q, C.Hdr .mul q → m0.dmem.get? q = m.dmem.get? q) ∧
    WordAt dT (slot C.F 56) 8 hv.cap.toNat ∧ (2 ≤ C.T → PoolWay rt C m σL l m0.dmem ∧ LinesOff C l .mul) ∧
    WordAt dT (slot C.F 128) 8 ((C.Q .mul).ent (C.Q .mul).P).toNat ∧ WordAt dT (slot C.F 152) 8 (C.Q .mul).P

@[inherit_doc MLoopEndAt]
def MLoopEnd (rt : Runtime) (S : Nat) (C : CallG) (m : MachineData) (σT : RtState) (dT : DataMem) : Prop :=
  ∃ (m0 : MachineData) (σL : RtState) (hv : VecHdr), MLoopEndAt rt S C m σT dT m0 σL hv C.lines

/-- **At the `MUL` table's inline path** (`.LBB507_172`): fewer than two tasks (R15) or threads. -/
def MInline (K0 : Nat) (rt : Runtime) (S : Nat) (m0 : MachineData) (K : BitVec 64 → Prop) (X : RCtx) (T : Nat)
    (st : MachineState) : Prop :=
  st.pc = Kraken.label! ".LRowSetAppend_172" ∧ ((reg st.data .r15).toNat < 2 ∨ T < 2) ∧
    MPubAt (K0 + b141Offset) rt S m0 K X st

end

end

public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {m0 : MachineData} {K : BitVec 64 → Prop} {X : RCtx}

/-- At the job's words, a byte off `low`, the table's header and the fresh bytes is the resize's start's. -/
theorem MJobW.byte {st : MachineState} (h : MJobW k rt S m0 K X st) (hF : FrameFit S X.F) {q : BitVec 64}
    (hlo : ¬ low X.F S q) (hh : ¬ hdr X.hb q) (hfr : ¬ X.Fresh q) : st.data.dmem.get? q = X.d0.get? q := by
  obtain ⟨-, σ, hc, cp, dp, dJ, hs, -, -, hsame, -⟩ := h
  rw [hsame q fun h' ↦ h'.elim (fun h' ↦ hlo (jobW_low hF h')) fun h' ↦ hlo (callSt_low hF h')]
  exact hs.same q fun h' ↦ h'.elim hlo fun h' ↦ h'.elim hh hfr

/-- At the job's words, a byte the resize keeps (off `low`) is the entry's. -/
theorem MJobW.keepK {st : MachineState} (h : MJobW k rt S m0 K X st) (hF : FrameFit S X.F) {q : BitVec 64}
    (hlo : ¬ low X.F S q) (hK : K q) : st.data.dmem.get? q = m0.dmem.get? q := by
  obtain ⟨-, σ, hc, cp, dp, dJ, hs, -, -, hsame, -⟩ := h
  rw [hsame q fun h' ↦ h'.elim (fun h' ↦ hlo (jobW_low hF h')) fun h' ↦ hlo (callSt_low hF h')]
  exact (hs.rs.keep q hK).1

end

section
variable [Host]

omit [Host] in
/-- A walk that is another's with the labels out moved by `f`, from the other's leaves. -/
theorem walk_relabel {r r' : Option (List Leaf)} {f : Label → Label} (h : r = r'.map (List.map (Leaf.relabel f)))
    {lv : List Leaf} (h' : r' = some lv) : r = some (lv.map (Leaf.relabel f)) := by
  rw [h, h']
  rfl

/-- **`IN_TASK`'s test at a table's job** (x86-64): from `MJobW` (directive 214 of the resize's segment at `kR`), `IN_TASK` `0` and
`TOPOLOGY` initialized, to `POOL`'s test (`TabPool`) or the inline path (`TabInline`). The code at `kP` is `segP`, whose walk is the
`MUL` table's with its labels out moved by `f` (`hW`). No contract is called. -/
theorem tab_pub_head {segP : List Directive} {f : Label → Label}
    (hW : run segP (jumpTable segP) [24] 11 pubS =
      (run mulPubSeg (jumpTable mulPubSeg) [24] 11 pubS).map (List.map (Leaf.relabel f)))
    {kP kR : Nat} (hp : Placed segP kP) (hk : kR + 203 = kP) {rt : Runtime} {S : Nat} {m0 : MachineData}
    {K : BitVec 64 → Prop} {X : RCtx} {T : Nat} (hF : FrameFit S X.F) {st : MachineState}
    (h : MJobW kR rt S m0 K X st) (hit : WordAt st.data.dmem X.tls 1 0)
    (htopo : TopologyAt T st.data.dmem) (hT64 : T < 2 ^ 64) (htNw : NoWrap (addrOf topologyLabel) topoBytes)
    (hitLow : ¬ low X.F S X.tls) (htopoLow : ∀ i < topoBytes, ¬ low X.F S (addrOf topologyLabel + BitVec.ofNat 64 i))
    (hitTopo : ¬ Statics X.tls) :
    Eventually (step1 Host.exe) (fun st' ↦ TabPool kP kR rt S m0 K X T st' ∨
      TabInline (f ".LRowSetAppend_172") kR rt S m0 K X T st') st := by
  have h' := h
  obtain ⟨hpc, σ, hc, cp, dp, dJ, hs, -, hkJ, -, -, hrsp, hdf, -, hr12, -⟩ := h'
  have hpc0 : st.pc = Host.addrOf (kP + 11) := by
    rw [hpc, ← hk]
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
  set n := (reg st.data .r15).toNat with hn
  have hr15 : reg st.data .r15 = BitVec.ofNat 64 n := (ofNat_toNat' _).symm
  have c_n : (SBool.cmp .ult .W64 (.reg .r15) (.lit 2)).eval env = decide (n < 2) := by
    show CmpOp.apply .ult .W64 (reg st.data .r15) (BitVec.ofNat 64 2) = _
    rw [hr15, ult_apply (BitVec.isLt _) (by decide)]
  have c_T : ((SBool.cmp .ult .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1)).or
      (SBool.cmp .eq .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1))).eval env =
      decide (T ≤ 1) := by
    show (CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (env.load 2 8 8) (env.load 2 0 8)) (BitVec.ofNat 64 1) ||
      CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (env.load 2 8 8) (env.load 2 0 8)) (BitVec.ofNat 64 1)) = _
    rw [hLe, hLp, add_ofNat_apply, ult_apply (by omega) (by decide), eq_apply (by omega) (by decide)]
    by_cases h1 : eff + perf < 1 <;> by_cases h2 : eff + perf = 1 <;> simp [h1, h2] <;> omega
  -- The memory after the walk: `IN_TASK` written, `1`.
  have post : ∀ {S' : SState} {st' : MachineState}, Match env S' st'.data → writesIn [1] S' = true →
      wroteAt 1 0 1 (.lit 1) S'.mem = true → S'.reg .rsp = some (.ptr 0 8) → S'.reg .r12 = some (.ptr 1 0) →
      S'.reg .r13 = some (.reg .r13) → S'.reg .r15 = some (.reg .r15) →
      MPubAt kR rt S m0 K X st' := by
    intro S' st' hm hwi wit hsp hs12 hs13 hs15
    replace wit := wroteAt_get wit
    refine ⟨st, h, hit, (hm.regs .rsp _ hsp).trans (fb_add8 X.F), hm.df.trans hdf,
      (hm.regs .r12 _ hs12).trans (add_ofInt_zero _), hm.regs .r13 _ hs13, hm.regs .r15 _ hs15, hm.kept_ro hwf,
      fun q hq ↦ get?_of_unwritten hm hwf (rs := [1]) hwi fun r hr b sz hb hin ↦ ?_, ?_⟩
    · rw [List.mem_singleton] at hr
      subst hr
      cases hb
      exact hq hin
    · have := wordAt1_of_bytesAt (hm.bytesAt_write (r := 1) rfl (o := 0) (n := 1) (by omega) wit)
        (by show (BitVec.ofNat 64 1).toNat < 256; decide)
      rw [add_ofNat_zero] at this
      exact this
  refine walk_then hp (walk_relabel hW wMulPub) hwf ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ hpc0 hm0
    ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_it] at hc1
    cases hc1
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_topo] at hc1
    cases hc1
  · rintro st' ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [c_n] at hc1
    have g := post hm' rfl rfl rfl rfl rfl rfl
    have e15 : reg st'.data .r15 = reg st.data .r15 := hm'.regs .r15 _ rfl
    exact .done _ (.inr ⟨hpc', .inl (by rw [e15]; exact of_decide_eq_true hc1), g⟩)
  · rintro st' ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [c_T] at hc1
    have g := post hm' rfl rfl rfl rfl rfl rfl
    exact .done _ (.inr ⟨hpc', .inr (by have := of_decide_eq_true hc1; omega), g⟩)
  · rintro st' ⟨hm', ⟨hc1, hc2, -⟩, hpc'⟩
    rw [c_T] at hc1
    rw [c_n] at hc2
    have g := post hm' rfl rfl rfl rfl rfl rfl
    have e15 : reg st'.data .r15 = reg st.data .r15 := hm'.regs .r15 _ rfl
    exact .done _ (.inl ⟨hpc', by rw [e15]; have := of_decide_eq_false hc2; omega,
      by have := of_decide_eq_false hc1; omega, g⟩)


omit [Host] in
/-- The `MUL` table's walk is its own, no label moved. -/
theorem mulPub_walk : run mulPubSeg (jumpTable mulPubSeg) [24] 11 pubS =
    (run mulPubSeg (jumpTable mulPubSeg) [24] 11 pubS).map (List.map (Leaf.relabel id)) := by
  rw [wMulPub]
  rfl

/-- **`IN_TASK`'s test at the `MUL` table's job** (`tab_pub_head` at the `MUL` table's code). -/
theorem mul_pub_head {K0 : Nat} (hcode : Placed code K0) {rt : Runtime} {S : Nat} {m0 : MachineData}
    {K : BitVec 64 → Prop} {X : RCtx} {T : Nat} (hF : FrameFit S X.F) {st : MachineState}
    (h : MJobW (K0 + b141Offset) rt S m0 K X st) (hit : WordAt st.data.dmem X.tls 1 0)
    (htopo : TopologyAt T st.data.dmem) (hT64 : T < 2 ^ 64) (htNw : NoWrap (addrOf topologyLabel) topoBytes)
    (hitLow : ¬ low X.F S X.tls) (htopoLow : ∀ i < topoBytes, ¬ low X.F S (addrOf topologyLabel + BitVec.ofNat 64 i))
    (hitTopo : ¬ Statics X.tls) :
    Eventually (step1 Host.exe) (fun st' ↦ MPool K0 rt S m0 K X T st' ∨ MInline K0 rt S m0 K X T st') st :=
  tab_pub_head mulPub_walk (mulPubSeg_placed hcode) (by rw [Nat.add_assoc, mulJob_eq]) hF h hit htopo hT64 htNw hitLow htopoLow
    hitTopo

end

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {K0 : Nat} {m : MachineData}

/-- **From a table's tasks' loop's end to its `IN_TASK` test and beyond** (x86-64): from `TEnd` of the table `t` (but `KECCAK`) at
`kT`, against its loop's start `m0`, the runtime `σL` there (not owning `IN_TASK`) and the lines `l`, with `IN_TASK` `0` at `m0`,
under `malloc`'s and `do_reserve_and_handle`'s contracts: the resize and copy (the table's code `T`, placed), the job's words and
`IN_TASK`'s test, to the inline path (`TabInline`) or `POOL`'s test (`TabPool`), with the loop's end facts (`TLoopEndAt`); or a
stop. `K` is what the resize keeps: the table's kept bytes but `IN_TASK` (`hKr`). -/
theorem tab_end_pub {t : Tbl} (ht : t ≠ .kec) {T : Tab} (hH : t.H = T.H) (hcb : t.cb = T.cb) (hR : T.RszOk) (hM : MalOk T)
    (hC : T.CopyOk) {kT k k1 k2 k3 kP : Nat} (hT : T.At k k1 k2 k3) (hlab : Host.addrOf (kT + t.iEnd) = Host.addrOf (k + 0))
    (hJ : run T.seg (jumpTable T.seg) [214] 203 frS = run mulTab.seg (jumpTable mulTab.seg) [214] 203 frS)
    {segP : List Directive} {f : Label → Label} (hW : run segP (jumpTable segP) [24] 11 pubS =
      (run mulPubSeg (jumpTable mulPubSeg) [24] 11 pubS).map (List.map (Leaf.relabel f)))
    (hpP : Placed segP kP) (hk : k + 203 = kP) (hmal : MallocSpec rt S)
    (hres : ReserveSpecFor coreReserveSym 24 8 true rt S) (h : AppendCallSite rt S Sw Sd C m) {K : BitVec 64 → Prop}
    (hKr : ∀ q, (C.ghost m.dmem).Krd t q → ¬ InRange C.it 1 q → K q) {m0 : MachineData} {σL : RtState}
    {l : Nat → BitVec 64 × Nat} {st : MachineState}
    (hE : TEnd t kT rt S m0 σL m0.dmem C.F (PartsBytes t.H (C.Q t)) (fun _ ↦ False) [] (C.Q t) (C.start t) C.it C.sf st)
    (hhdr : ∀ q, C.Hdr t q → m0.dmem.get? q = m.dmem.get? q) (g : TabGap t S C m m0 σL K) (hown : ¬ σL.own C.it)
    (hit0 : WordAt m0.dmem C.it 1 0) (hw0 : 2 ≤ C.T → PoolWay rt C m σL l m0.dmem ∧ LinesOff C l t) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ σT d0 hv, TLoopEndAt t K rt S C m σT d0 m0 σL hv l ∧
      (TabInline (f ".LRowSetAppend_172") k rt S m K (tblCtx C t σT d0) C.T st' ∨
        TabPool kP k rt S m K (tblCtx C t σT d0) C.T st')) ∨ AtStop st') st := by
  have hP := h.toAppendCallPre
  have hA := append_call_pre hP
  have hF : FrameFit S C.F := hP.frameFit
  have hii : InRange C.it 1 C.it := by
    show (C.it - C.it).toNat < 1
    rw [BitVec.sub_self]
    decide
  have hfx := hP.fixed C.it (.inl (CallG.fixed_of (.inr (.inr (.inl hii)))))
  have hitLow : ¬ low C.F S C.it := fun hl ↦ hfx.2.2.2.1 (hP.low_scr hl)
  have hmap0 : (m0.dmem.get? C.it).isSome := by
    have := hit0.1 0 (by decide)
    rwa [add_ofNat_zero] at this
  have hpe := hA.pub t
  have hpub := hpe.pub
  have hitSt : ¬ Statics C.it := hpub.itStatics
  have htopo0 : TopologyAt C.T m.dmem := hpub.topo
  -- `TOPOLOGY`'s bytes: kept by the resize.
  have hK : ∀ i < topoBytes, K (addrOf topologyLabel + BitVec.ofNat 64 i) := fun i hi ↦
    hKr _ (hpe.pubK _ (.inl (.inl (inRange_off0 hi (by decide))))) fun hin ↦ by
      have e := eq_of_inRange_one hin
      exact hitSt (e ▸ .inl (inRange_off0 hi (by decide)))
  have hdr32 : ∀ {q}, hdr (C.sf + BitVec.ofNat 64 t.H) q → C.Hdr t q := fun {q} hq ↦ show InRange _ 32 q by
    have hw : InRange _ 24 q := hq
    unfold InRange at hw ⊢
    exact Nat.lt_trans hw (by decide)
  obtain ⟨σT, hv, hst, hy, hx, hi, hl, hfr, hdone⟩ := tab_rstart hH hcb hlab hP hE hhdr g
  have hownT := hl.ownL
  have hsameT := hl.same
  have hLE : TLoopEndAt t K rt S C m σT st.data.dmem m0 σL hv l := ⟨hl, hfr.le, hfr.ptr, hfr.wn, hdone, g, hown,
    by have := hit0.1 0 (by decide); rwa [add_ofNat_zero] at this, hfr.wtls, hfr.wsf, hfr.wend, hfr.wpp ht, hhdr,
    hfr.cap, hw0, hfr.last, hfr.wP⟩
  -- `IN_TASK` at the tasks' end: as at `.LBB507_105`.
  have hit2 : WordAt st.data.dmem C.it 1 0 := hit0.of_agree fun i hi' ↦ by
    obtain rfl : i = 0 := by omega
    rw [add_ofNat_zero]
    exact hsameT _ fun h' ↦ h'.elim hitLow fun h' ↦ h'.elim hown (isSome_not_isNone hmap0)
  have hnotFresh : ¬ (tblCtx C t σT st.data.dmem).Fresh C.it := by
    rintro (ho | hn | ⟨b, hb, hin⟩)
    · rcases hownT _ ho with h' | h'
      · exact hown h'
      · exact isSome_not_isNone hmap0 h'
    · have := hit2.1 0 (by decide)
      rw [add_ofNat_zero] at this
      exact isSome_not_isNone this hn
    · exact hfx.2.2.1 ⟨b, hP.blk_live (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb))), hin⟩
  have hnotHdr : ¬ hdr (tblCtx C t σT st.data.dmem).hb C.it := fun hh ↦
    (hP.hdrApart t C.it (hdr32 hh)).2.2.1 hii
  refine (tab_to_job hR hM hC hT hmal hres hy hx hi hst).bind fun st3 h3 ↦ ?_
  rcases h3 with h3 | h3
  swap
  · exact .done _ (.inr h3)
  refine (tab_job_words hJ hT.seg hy h3).bind fun st4 h4 ↦ ?_
  have hit4 : WordAt st4.data.dmem C.it 1 0 := hit2.of_agree fun i hi' ↦ by
    obtain rfl : i = 0 := by omega
    rw [add_ofNat_zero]
    exact MJobW.byte h4 hF hitLow hnotHdr hnotFresh
  have htopo4 : TopologyAt C.T st4.data.dmem := TopologyAt.of_agree htopo0 fun i hi' ↦
    MJobW.keepK h4 hF (hy.keepLow _ (hK i hi')) (hK i hi')
  exact (tab_pub_head hW hpP hk hF h4 hit4 htopo4 hpe.tlt hpub.topoNw hitLow (fun i hi' ↦ hy.keepLow _ (hK i hi'))
    hitSt).mono fun _ h5 ↦ .inl ⟨σT, st.data.dmem, hv, hLE, h5.symm⟩

/-- **From the `MUL` table's tasks' loop's start to its `IN_TASK` test and beyond** (x86-64): from `MulStartAt` at the machine
`m0` of `.LBB507_105`, the runtime `σL` there (not owning `IN_TASK`) and the lines `l`, with `IN_TASK` `0` at `m0`, for a call
with `AppendCallSite`, the pinned code, placed at `K0`, under `grow_one`'s, `malloc`'s and `do_reserve_and_handle`'s contracts:
the `MUL` table's tasks' loop, resize, copy and job's words, `IN_TASK` `0` at its test, to the `MUL` table's inline path
(`MInline`) or `POOL`'s test (`MPool`), for the resize's context `mulCtx` at the tasks' end, the loop's end facts there
(`MLoopEndAt` from `m0`, `σL`, `l`); or a stop. -/
theorem mul_start_pub (hcode : Placed code K0) (hgrow : GrowOneSpecFor eventGrowOneSym 32 8 rt S)
    (hmal : MallocSpec rt S) (hres : ReserveSpecFor coreReserveSym 24 8 true rt S) (h : AppendCallSite rt S Sw Sd C m)
    {m0 : MachineData} {σL : RtState} {l : Nat → BitVec 64 × Nat} {st1 : MachineState}
    (h1 : MulStartAt K0 rt S C m m0 σL l st1) (hown : ¬ σL.own C.it) (hit0 : WordAt m0.dmem C.it 1 0) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ σT d0 hv, MLoopEndAt rt S C m σT d0 m0 σL hv l ∧
      (MInline K0 rt S m (mulKr C m) (mulCtx C σT d0) C.T st' ∨ MPool K0 rt S m (mulKr C m) (mulCtx C σT d0) C.T st')) ∨
      AtStop st') st1 := by
  refine (append_mulTasks_at hcode hgrow h h1).bind fun st2 h2 ↦ ?_
  rcases h2 with h2 | h2
  · exact tab_end_pub (by decide) rfl rfl mulTab_rszOk mulMalOk mulTab_copyOk (mulTab_at hcode)
      (((mulTSeg_placed hcode).label (j := Tbl.mul.iEnd) rfl).symm.trans ((mulTab_at hcode).seg.label (j := 0) rfl)) rfl
      mulPub_walk (mulPubSeg_placed hcode) (by rw [Nat.add_assoc, mulJob_eq]) hmal hres h (fun _ hk hi ↦ ⟨hk, hi⟩) h2.2.1
      h2.2.2.1 h2.2.2.2.1 hown hit0 h1.2.2.2.2.2
  · exact .done _ (.inr h2)

/-- **From the `XOR` table's inline path to the `MUL` table's `IN_TASK` test and beyond** (x86-64): from `.LBB507_105` after the
`XOR` table's inline dispatch and frees (`AtXDropped`): `append_mulStart_at`, then `mul_start_pub` with `IN_TASK` the `0` that
the inline path wrote (`AtXDropped.inTask`), the loop's end facts for the entry's lines (`MLoopEnd`). -/
theorem mul_xdropped_pub (hcode : Placed code K0) (hgrow : GrowOneSpecFor eventGrowOneSym 32 8 rt S)
    (hmal : MallocSpec rt S) (hres : ReserveSpecFor coreReserveSym 24 8 true rt S) (h : AppendCallSite rt S Sw Sd C m)
    {st : MachineState} (hs : AtXDropped K0 rt S C m st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ σT d0, MLoopEnd rt S C m σT d0 ∧
      (MInline K0 rt S m (mulKr C m) (mulCtx C σT d0) C.T st' ∨ MPool K0 rt S m (mulKr C m) (mulCtx C σT d0) C.T st')) ∨
      AtStop st') st :=
  (append_mulStart_at hcode h hs).bind fun _ ⟨σL, h1, hown⟩ ↦
    (mul_start_pub hcode hgrow hmal hres h h1 hown hs.inTask).mono fun _ h2 ↦
      h2.imp_left fun ⟨σT, d0, hv, hE, h5⟩ ↦ ⟨σT, d0, ⟨st.data, σL, hv, hE⟩, h5⟩

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mulPubSeg_placed
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.MJobW.byte
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.MJobW.keepK
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.tab_pub_head
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mul_pub_head
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.tab_end_pub
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mul_xdropped_pub
