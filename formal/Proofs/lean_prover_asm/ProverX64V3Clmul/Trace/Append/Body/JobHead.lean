module

public import ProverX64V3Clmul.Trace.Append.Body.MulJob
public import ProverX64V3Clmul.Trace.Append.Body.XHead
public import ProverX64V3Clmul.Trace.Append.Publish

/-!
# A job's head with the task count in the frame, and `IN_TASK`'s test (x86-64)

The `SET` and `KECCAK` tables' jobs store the task count in the frame, at `F + o` (`o` 24 and 128). Each table's code has its own
registers and directives, so the two proofs take what they read of a walk as a check of its leaves:

- `job_head`: from the job (`DstOk`, the chunks' count in the register `rc`) to `IN_TASK`'s test, one leaf that passes `HeadLeaf`:
  the job's words (`XWords`) and the count (the tasks' `Vec`'s length, `F + 72`) written, nothing else (`cJobW o`);
- `job_pub`: `IN_TASK`'s test, set, and the tests of the count and of the threads' count, five leaves that pass `PubCheck`: with
  two tasks and two threads at least to `POOL`'s test, else to the inline path.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec

@[expose] public section

/-- The frame's bytes that a job's head writes: the job's words (`jobW`) and the task count at `F + o`. -/
def cJobW (o : Nat) (F q : BitVec 64) : Prop := jobW F q ∨ InRange (slot F o) 8 q

/-- **What a job's head's leaf writes**, the chunks' count in `rc`, `dst` in RAX, the task count at `F + o`: a check. -/
def HeadLeaf (rc : Reg64) (o : Nat) (S' : SState) : Prop :=
  writesIn [0] S' = true ∧ keepsOff 0 176 [(0, 8), (o + 8, o + 16), (104, 136), (144, 160)] S'.mem = true ∧
    wroteAt 0 104 8 (.ptr 0 144) S'.mem = true ∧ wroteAt 0 112 8 (.reg rc) S'.mem = true ∧
    wroteAt 0 120 8 (.reg .rax) S'.mem = true ∧ wroteAt 0 128 8 (.reg rc) S'.mem = true ∧
    wroteAt 0 144 8 (.ptr 0 64) S'.mem = true ∧ wroteAt 0 152 8 (.ptr 0 112) S'.mem = true ∧
    wroteAt 0 (o + 8) 8 (.load 0 80 8) S'.mem = true ∧ S'.reg .rsp = some (.ptr 0 8)

/-- At `IN_TASK`'s test: `pubS` with `IN_TASK`'s address in `ri`. -/
def pubSR (ri : Reg64) : SState := initRo [2] [176, 1, 20] [(.rsp, .ptr 0 8), (ri, .ptr 1 0)] [(topologyLabel, 2)]

/-- `IN_TASK` not `0`; `TOPOLOGY`'s `Once` word not `0`. -/
def pubSide : List (SBool × Bool) :=
  [((SBool.cmp .eq .W8 (.load 1 0 1) (.lit 0)).not, true),
    ((SBool.cmp .eq .W32 (.bin .and .W32 (.load 2 16 4) (.load 2 16 4)) (.lit 0)).not, true)]

/-- Fewer than two tasks, the count at `F + o`. -/
def pubN (o : Nat) : SBool := .cmp .ult .W64 (.load 0 (o + 8) 8) (.lit 2)

/-- Fewer than two threads. -/
def pubT : SBool :=
  (SBool.cmp .ult .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1)).or
    (SBool.cmp .eq .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1))

/-- **A leaf of `IN_TASK`'s test**: a side exit (`pubSide`), or `IN_TASK` set, the registers `rs` kept, and the inline path (out to
`lI`) with fewer than two tasks or threads or `POOL`'s test (directive `j`) with two of each at least: a check. -/
def PubCheck (ri : Reg64) (rs : List Reg64) (o : Nat) (lI : Label) (j : Nat) (lf : Leaf) : Prop :=
  (match lf.stop with | .out _ | .at _ => True | _ => False) ∧
    ((∃ c ∈ lf.conds, c ∈ pubSide) ∨
      ((writesIn [1] lf.S = true ∧ wroteAt 1 0 1 (.lit 1) lf.S.mem = true ∧ lf.S.reg .rsp = some (.ptr 0 8) ∧
          lf.S.reg ri = some (.ptr 1 0) ∧ ∀ r ∈ rs, lf.S.reg r = some (.reg r)) ∧
        ((lf.stop = .out lI ∧ ((pubN o, true) ∈ lf.conds ∨ (pubT, true) ∈ lf.conds)) ∨
          (lf.stop = .at j ∧ (pubN o, false) ∈ lf.conds ∧ (pubT, false) ∈ lf.conds))))

instance (ri : Reg64) (rs : List Reg64) (o : Nat) (lI : Label) (j : Nat) (lf : Leaf) : Decidable (PubCheck ri rs o lI j lf) := by
  unfold PubCheck
  cases lf.stop <;> infer_instance

instance (rc : Reg64) (o : Nat) (S' : SState) : Decidable (HeadLeaf rc o S') := by unfold HeadLeaf; infer_instance

end

public section

theorem cJobW_low {S o : Nat} {F q : BitVec 64} (hF : FrameFit S F) (ho : o + 8 ≤ 168) (h : cJobW o F q) : low F S q :=
  h.elim (jobW_low hF) (slot_range_low hF ho)

/-- The frame's offsets that a job's head writes are `cJobW`'s or the return slot. -/
theorem cWritten_w {S o : Nat} {F q : BitVec 64} (hF : FrameFit S F) (ho : o + 8 ≤ 168) (hin : InRange (F - 8#64) 176 q)
    (h : ∃ ab ∈ [((0 : Nat), (8 : Nat)), (o + 8, o + 16), (104, 136), (144, 160)],
      ab.1 ≤ (q - (F - 8#64)).toNat ∧ (q - (F - 8#64)).toNat < ab.2) :
    cJobW o F q ∨ callSt F S q := by
  have h1 := hF.fb
  have h2 := hF.lowBase
  have hh := hF.hi
  have hl := hF.lo
  have e24 := hF.slot_toNat (o := o) (by omega)
  have e96 := hF.slot_toNat (o := 96) (by omega)
  have e136 := hF.slot_toNat (o := 136) (by omega)
  have hq := (Sym.inRange_iff (by omega)).mp hin
  have hoff : (q - (F - 8#64)).toNat = q.toNat - (F.toNat - 8) := by
    have := q.isLt
    have := F.isLt
    rw [BitVec.toNat_sub]
    omega
  obtain ⟨ab, hab, ha1, ha2⟩ := h
  rw [hoff] at ha1 ha2
  unfold cJobW jobW callSt
  rw [Sym.inRange_iff (by omega), Sym.inRange_iff (by omega), Sym.inRange_iff (by omega), Sym.inRange_iff (by omega)]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
  rcases hab with rfl | rfl | rfl | rfl <;> dsimp only at ha1 ha2 <;> omega

section
variable [Host] {seg : List Directive} {k i j o : Nat} {cuts : List Nat} {rt : Runtime} {S : Nat} {m0 : MachineData}
  {K : BitVec 64 → Prop} {X : RCtx}

/-- **A job's head** (x86-64): from the job's state at directive `i` of `seg`, placed at `k`, the walk's one leaf (`HeadLeaf`) at
`j`: from the job's memory, kept, only `cJobW o` (or the call's stack) changed; the job's words; the task count at `F + o`, the
word at `F + 72`; a register that the leaf holds as a register's or as a frame's word's value has it. No contract is called. -/
theorem job_head (hp : Placed seg k) {S' : SState}
    (hw : run seg (jumpTable seg) cuts i frS = some [{ conds := [], S := S', stop := .at j }]) {rc : Reg64}
    (hl : HeadLeaf rc o S') (ho : o + 8 ≤ 168) (hy : RHyp S X.F K X.hb) {st : MachineState} (hpc : st.pc = Host.addrOf (k + i))
    {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64}
    (hs : AState rt S m0 K X σ hc cp (chunksOf X.E) (chunksOf X.E) st.data.dmem) (hd : DstOk X σ hc cp dp st.data.dmem)
    (hrsp : reg st.data .rsp = X.F) (hdf : st.data.df = false) (hrax : reg st.data .rax = dp)
    (hrc : reg st.data rc = BitVec.ofNat 64 (chunksOf X.E)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + j) ∧ ∃ dJ : DataMem,
      AState rt S m0 K X σ hc cp (chunksOf X.E) (chunksOf X.E) dJ ∧ DstOk X σ hc cp dp dJ ∧
      Kept dJ st'.data.dmem ∧ SameOutside dJ st'.data.dmem (fun q ↦ cJobW o X.F q ∨ callSt X.F S q) ∧
      XWords X.F (chunksOf X.E) dp st'.data.dmem ∧
      (∃ n, WordAt st'.data.dmem (slot X.F o) 8 n ∧ ∀ v, WordAt dJ (slot X.F 72) 8 v → n = v) ∧
      reg st'.data .rsp = X.F ∧ st'.data.df = false ∧
      (∀ r r', S'.reg r = some (.reg r') → reg st'.data r = reg st.data r') ∧
      ∀ r o' v, S'.reg r = some (.load 0 (o' + 8) 8) → o' + 8 ≤ 168 → WordAt dJ (slot X.F o') 8 v →
        reg st'.data r = BitVec.ofNat 64 v) st := by
  obtain ⟨hwi, hko, w96, w104, w112, w120, w136, w144, wo, hsp⟩ := hl
  have hF := hy.frame
  have hC64 : chunksOf X.E < 2 ^ 64 := by
    have := hs.capC
    have := hc.cap.isLt
    omega
  let env : Env := Env.ofMachine st.data [(X.F - 8#64, 176)]
  have hfm : Mapped st.data.dmem (X.F - 8#64) 176 := fun i hi ↦ (hs.rs.lowOk _ (frame_low hF hi)).1
  have hwf : env.WF := Env.wf_of ⟨⟨hfm, hF.noWrap⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hb0 : env.regions[0]? = some (X.F - 8#64, 176) := rfl
  have hm0 : Match env frS st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg st.data .rsp = X.F - 8#64 + BitVec.ofInt 64 8
    rw [hrsp, fb_add8]
  refine walk_then hp hw hwf.toWFRo ⟨trivial, trivial⟩ hpc hm0 ⟨?_, trivial⟩
  rintro ⟨d1, pc1⟩ ⟨hm1, -, hpc1⟩
  simp only [Stop.Ok] at hpc1
  subst hpc1
  have hpt : ∀ {x : Int} (o : Nat), x = ((o + 8 : Nat) : Int) → (Sym.ptr 0 x).eval env = slot X.F o :=
    fun o hx' ↦ ptr_slot X.F o hx'
  have hrcv : ((Sym.reg rc).eval env).toNat = chunksOf X.E := by
    show (reg st.data rc).toNat = _
    rw [hrc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hC64]
  have w1 : XWords X.F (chunksOf X.E) dp d1.dmem := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := frame_write hm1 hb0 (o := 96) (by omega) (wroteAt_get w96)
      rwa [hpt (x := 144) 136 rfl] at this
    · have := frame_write hm1 hb0 (o := 104) (by omega) (wroteAt_get w104)
      rwa [hrcv] at this
    · have := frame_write hm1 hb0 (o := 112) (by omega) (wroteAt_get w112)
      rwa [show (Sym.reg .rax).eval env = dp from hrax] at this
    · have := frame_write hm1 hb0 (o := 120) (by omega) (wroteAt_get w120)
      rwa [hrcv] at this
    · have := frame_write hm1 hb0 (o := 136) (by omega) (wroteAt_get w136)
      rwa [hpt (x := 64) 56 rfl] at this
    · have := frame_write hm1 hb0 (o := 144) (by omega) (wroteAt_get w144)
      rwa [hpt (x := 112) 104 rfl] at this
  have wn : ∃ n, WordAt d1.dmem (slot X.F o) 8 n ∧ ∀ v, WordAt st.data.dmem (slot X.F 72) 8 v → n = v :=
    ⟨_, frame_write hm1 hb0 (o := o) (by omega) (wroteAt_get wo), fun v hv ↦ by
        have hv64 : v < 2 ^ 64 := hv.2 ▸ wordOf_lt_pow st.data.dmem (slot X.F 72) 8
        rw [show (Sym.load 0 80 8).eval env = BitVec.ofNat 64 v from frame_load (o := 72) rfl rfl hv, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hv64]⟩
  have hout : ∀ q, ¬ InRange (X.F - 8#64) 176 q → d1.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
    get?_of_unwritten hm1 hwf.toWFRo (rs := [0]) hwi fun r' hr b sz hb hin ↦ by
      rw [List.mem_singleton] at hr
      subst hr
      rw [hb0] at hb
      cases hb
      exact hq hin
  refine .done _ ⟨rfl, st.data.dmem, hs, hd, hm1.kept hwf, fun q hq ↦ ?_, w1, wn, (hm1.regs .rsp _ hsp).trans (fb_add8 X.F),
    hm1.df.trans hdf, fun r r' h ↦ hm1.regs r _ h, fun r o' v h ho' hv ↦ (hm1.regs r _ h).trans (frame_load (o := o') rfl rfl hv)⟩
  simp only [not_or] at hq
  obtain ⟨hj, hcs⟩ := hq
  by_cases hin : InRange (X.F - 8#64) 176 q
  · exact frame_same hm1 hwf.toWFRo hb0 (rs := []) hwi
      (P := fun i ↦ ∃ ab ∈ [((0 : Nat), (8 : Nat)), (o + 8, o + 16), (104, 136), (144, 160)], ab.1 ≤ i ∧ i < ab.2)
      (fun i hi hP ↦ keepsOff_none hko hi fun ab hab h ↦ hP ⟨ab, hab, h⟩)
      (fun hin' hP ↦ (cWritten_w hF ho hin' hP).elim hj hcs) (fun r' hr ↦ by cases hr)
  · exact hout q hin

/-- **`IN_TASK`'s test at a job whose task count is in the frame** (x86-64): from directive `i` of `seg`, placed at `k`, with
`IN_TASK` (at `it`, the register `ri`) `0`, `TOPOLOGY` initialized with `T` threads and the task count `n` at `F + o`: to `POOL`'s
test (directive `j`) with two tasks and two threads at least, or to the inline path (`lI`); `IN_TASK` set, no other byte changed,
the registers `rs` kept. No contract is called. -/
theorem job_pub (hp : Placed seg k) {ri : Reg64} {Ls : List Leaf}
    (hw : run seg (jumpTable seg) cuts i (pubSR ri) = some Ls) {rs : List Reg64} {lI : Label}
    (hl : ∀ lf ∈ Ls, PubCheck ri rs o lI j lf) (ho : o + 8 ≤ 168) {F it : BitVec 64} {T n : Nat} (hF : FrameFit S F)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + i)) (hfm : Mapped st.data.dmem (F - 8#64) 176)
    (hrsp : reg st.data .rsp = F) (hdf : st.data.df = false) (hri : reg st.data ri = it) (hit : WordAt st.data.dmem it 1 0)
    (hn : WordAt st.data.dmem (slot F o) 8 n) (htopo : TopologyAt T st.data.dmem) (hT64 : T < 2 ^ 64)
    (htNw : NoWrap (addrOf topologyLabel) topoBytes) (hitLow : ¬ low F S it)
    (htopoLow : ∀ i < topoBytes, ¬ low F S (addrOf topologyLabel + BitVec.ofNat 64 i)) (hitTopo : ¬ Statics it) :
    Eventually (step1 Host.exe) (fun st' ↦
      ((st'.pc = Host.addrOf (k + j) ∧ 2 ≤ n ∧ 2 ≤ T) ∨ (st'.pc = Kraken.label! lI ∧ (n < 2 ∨ T < 2))) ∧
      reg st'.data .rsp = F ∧ st'.data.df = false ∧ reg st'.data ri = it ∧ (∀ r ∈ rs, reg st'.data r = reg st.data r) ∧
      Kept st.data.dmem st'.data.dmem ∧ SameOutside st.data.dmem st'.data.dmem (InRange it 1) ∧
      WordAt st'.data.dmem it 1 1 ∧ WordAt st'.data.dmem (slot F o) 8 n) st := by
  obtain ⟨perf, eff, hperf, heff, hT, hT1⟩ := TopologyAt.counts htopo
  have hitLow' : ∀ i < 1, ¬ low F S (it + BitVec.ofNat 64 i) := fun i hi ↦ by
    obtain rfl : i = 0 := by omega
    rw [add_ofNat_zero]
    exact hitLow
  have hitTopo' : Apart it 1 (addrOf topologyLabel) topoBytes :=
    apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ by
      have e := eq_of_inRange_one hin
      exact hitTopo (e ▸ .inl (inRange_off0 hi (by decide)))
  let env : Env := { Env.ofMachine st.data [(F - 8#64, 176), (it, 1), (addrOf topologyLabel, topoBytes)]
    with roRegions := [2] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨hfm, hF.noWrap⟩, ⟨hit.1, it.isLt⟩, ⟨TopologyAt.mapped htopo, htNw⟩, trivial⟩ ?_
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
  have hm0 : Match env (pubSR ri) st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
    · show reg st.data .rsp = F - 8#64 + BitVec.ofInt 64 8
      rw [hrsp, fb_add8]
    · show reg st.data ri = it + BitVec.ofInt 64 0
      rw [hri, add_ofInt_zero]
  have hL1 : env.load 1 0 1 = BitVec.ofNat 64 0 :=
    eval_load (by show WordAt st.data.dmem (it + BitVec.ofNat 64 0) 1 0; rw [add_ofNat_zero]; exact hit)
  have hL2 : env.load 2 16 4 = BitVec.ofNat 64 0 :=
    eval_load (by show WordAt st.data.dmem (addrOf topologyLabel + BitVec.ofNat 64 16) 4 0
                  exact TopologyAt.once htopo)
  have hLp : env.load 2 0 8 = BitVec.ofNat 64 perf :=
    eval_load (by show WordAt st.data.dmem (addrOf topologyLabel + BitVec.ofNat 64 0) 8 perf
                  rw [add_ofNat_zero]; exact hperf)
  have hLe : env.load 2 8 8 = BitVec.ofNat 64 eff :=
    eval_load (by show WordAt st.data.dmem (addrOf topologyLabel + BitVec.ofNat 64 8) 8 eff
                  exact heff)
  have c_side : ∀ c ∈ pubSide, c.1.eval env ≠ c.2 := by
    intro c hc
    simp only [pubSide, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · show (!CmpOp.apply .eq .W8 (env.load 1 0 1) (BitVec.ofNat 64 0)) ≠ true
      rw [hL1]; decide
    · show (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (env.load 2 16 4) (env.load 2 16 4)) (BitVec.ofNat 64 0)) ≠ true
      rw [hL2]; decide
  -- The task count: the frame's word at `F + o`.
  have hn64 : n < 2 ^ 64 := hn.2 ▸ wordOf_lt_pow st.data.dmem (slot F o) 8
  have c_n : (pubN o).eval env = decide (n < 2) := by
    show CmpOp.apply .ult .W64 ((Sym.load 0 (o + 8) 8).eval env) (BitVec.ofNat 64 2) = _
    rw [show (Sym.load 0 (o + 8) 8).eval env = BitVec.ofNat 64 n from frame_load (o := o) rfl rfl hn, ult_apply hn64 (by decide)]
  have c_T : pubT.eval env = decide (T ≤ 1) := by
    show (CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (env.load 2 8 8) (env.load 2 0 8)) (BitVec.ofNat 64 1) ||
      CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (env.load 2 8 8) (env.load 2 0 8)) (BitVec.ofNat 64 1)) = _
    rw [hLe, hLp, add_ofNat_apply, ult_apply (by omega) (by decide), eq_apply (by omega) (by decide)]
    by_cases h1 : eff + perf < 1 <;> by_cases h2 : eff + perf = 1 <;> simp [h1, h2] <;> omega
  refine walk_cases hp hw hwf (fun lf hlf ↦ ?_) hpc hm0 fun lf hlf st' ⟨hm, hcs, hst⟩ ↦ ?_
  · have := (hl lf hlf).1
    cases hs : lf.stop <;> rw [hs] at this <;> trivial
  rcases (hl lf hlf).2 with ⟨c, hc, hs⟩ | ⟨⟨hwi, wit, hsp, hsi, hrs⟩, hstop⟩
  · exact absurd (mem_of_allOf hcs hc) (c_side c hs)
  have hsame : SameOutside st.data.dmem st'.data.dmem (InRange it 1) :=
    fun q hq ↦ get?_of_unwritten hm hwf (rs := [1]) hwi fun r hr b sz hb hin ↦ by
      rw [List.mem_singleton] at hr
      subst hr
      cases hb
      exact hq hin
  refine .done _ ⟨?_, (hm.regs .rsp _ hsp).trans (fb_add8 F), hm.df.trans hdf, (hm.regs ri _ hsi).trans (add_ofInt_zero _),
    fun r hr ↦ hm.regs r _ (hrs r hr), hm.kept_ro hwf, hsame, ?_, hn.of_agree fun i hi ↦ hsame _ fun hin ↦ ?_⟩
  · rcases hstop with ⟨hs, h1 | h1⟩ | ⟨hs, h1, h2⟩ <;> rw [hs] at hst
    · have := (c_n.symm.trans (mem_of_allOf hcs h1))
      exact .inr ⟨hst, .inl (of_decide_eq_true this)⟩
    · have := of_decide_eq_true (c_T.symm.trans (mem_of_allOf hcs h1))
      exact .inr ⟨hst, .inr (by omega)⟩
    · have e1 := of_decide_eq_false (c_n.symm.trans (mem_of_allOf hcs h1))
      have e2 := of_decide_eq_false (c_T.symm.trans (mem_of_allOf hcs h2))
      exact .inl ⟨hst, by omega, by omega⟩
  · have := wordAt1_of_bytesAt (hm.bytesAt_write (r := 1) rfl (o := 0) (n := 1) (by omega) (wroteAt_get wit))
      (by show (BitVec.ofNat 64 1).toNat < 256; decide)
    rw [add_ofNat_zero] at this
    exact this
  · rw [← eq_of_inRange_one hin] at hitLow
    exact hitLow (slot_range_low hF ho (inRange_off0 hi (by decide)))

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.job_head
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.job_pub
