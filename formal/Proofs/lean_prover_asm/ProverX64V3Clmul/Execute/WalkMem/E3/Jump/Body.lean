module

public import ProverX64V3Clmul.Execute.WalkMem.Fails
public import ProverX64V3Clmul.Execute.WalkMem.E3.Jump.ReadWalks
public import ProverX64V3Clmul.Execute.WalkMem.E3.Jump.Entry
public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Model
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Prefix.Read
public import ProverX64V3Clmul.Execute.WalkMem.E3.Row

/-!
# `walk::<Mem>`'s `Jump` handler (x86-64): the body's cuts

From the reads (3806, `ReadSt`) the body runs, each segment from the op's entry state `s0` at `m0`:

| cut | where | what is known |
|---|---|---|
| `AtD` | `3854`, `d`'s ensure | `c` read and in `K`: its word's low lane at `96(%rsp)`, its count at `48(%rsp)` |
| `AtF` | `3901`, `f`'s ensure | `d` read and in `K`: its low lane in RBP, its count at `448(%rsp)` |
| `AtRow` | `3949`, the chunk test | `f` read and in `K`: its low lane at `128(%rsp)`, its count in R12 |

Each carries `JRun`: the loop at `s`, a `Step` from `s0`, the fixed locals kept, the pc's `u32`
(`20`), the step count (`1232`) and the bytecode count (`1264`) as at the entry, the run as at the
entry; and `JOp`, the op's facts.

- `k_branch`: a `K` test (`(r ∨ r') = 0` of the word's upper lanes), to the fault's block or on;
- `k_err`: the `NotInK` error from its block (`ExecError::new`, then the error exit), `OpPost`'s error branch.
- `word_through`: a frame word off a read's spills, kept through the read.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Jump

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec execErrorNewLabel)
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref (ErrCallLeaf errRetS errRetLeaf err_exit)
open ProverAsm.Model.Execute (Op maxCells Mem Fault)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-! ## The words -/

/-- A `K` limb is zero exactly when its lane is. -/
theorem K_eq_zero_iff (x : LeanVM.Parameters.K) : x = 0 ↔ x.lane.toNat = 0 := by
  cases x with
  | ofLane l =>
    show LeanVM.Parameters.K.ofLane l = LeanVM.Parameters.K.ofLane 0 ↔ _
    rw [LeanVM.Parameters.K.ofLane.injEq, ← UInt64.toNat_inj]
    rfl

/-- A read's count after at most two reads past a step's entry, plus one, fits 32 bits. -/
theorem count_lt {x : Mem GPow} {steps j : Nat} (hle : x.CountsLe) (hc : x.counts ≤ 30 * steps + j)
    (hj : j ≤ 2) (hs : steps < ProverAsm.Model.Execute.maxSteps) (a : Nat) :
    (x.cells a).count + 1 < 2 ^ 32 := by
  have h1 := hle a
  have hms : ProverAsm.Model.Execute.maxSteps = 134217728 := by decide
  omega

variable [Host]

/-! ## The cuts -/

/-- **At a cut of the body** entered at `m0` in `s0`: the loop in `s`, a `Step` from `s0`, the
fixed locals kept; the pc's `u32`, the step count and the bytecode count as at the entry; the run,
the Keccak states, the steps, the rows and the lanes as at the entry. -/
structure JRun (c : Ctx) (s0 : LS) (L : Nat) (m0 : MachineData) (s : LS) (m : MachineData) :
    Prop where
  on : On c s L m
  step : Step c s0 s [] m0 m
  keeps : KeepsSlots c m0 m
  pc : WordAt m.dmem (c.slot 20) 4 s0.r.pc
  steps : WordAt m.dmem (c.slot 1232) 8 s0.r.steps
  count : WordAt m.dmem (c.slot 1264) 8 (s0.r.bytecodeCount s0.r.pc - 1)
  same : s.r = s0.r ∧ s.ks = s0.ks ∧ s.es = s0.es ∧ s.rh = s0.rh ∧ s.hk = s0.hk
  /-- The table's row count is the entry's. -/
  rowsW : ∀ n, WordAt m0.dmem (c.slot 1640) 8 n → WordAt m.dmem (c.slot 1640) 8 n

/-- **The op's facts**: the three cells in range, the op the program's instruction, the counts in
range at the entry. -/
structure JOp (c : Ctx) (s0 : LS) (oc od of : Nat) : Prop where
  lt : s0.r.fp + oc < maxCells ∧ s0.r.fp + od < maxCells ∧ s0.r.fp + of < maxCells
  ins : OpIns (.jump oc od of) (ProverAsm.Model.Trace.insAt c.prog s0.r.pc)
  cnt : s0.mem.CountsLe ∧ s0.mem.counts ≤ 30 * s0.r.steps ∧
    (∀ i, s0.r.bytecodeCount i ≤ s0.r.steps + 1) ∧ s0.r.steps < ProverAsm.Model.Execute.maxSteps
  reads : ReadsFit s0.mem s0.r.steps 0

/-- **At `d`'s ensure** (`3854`): `c` read and in `K`; RBX `ad`, RDI the `Mem`; `af` at
`112(%rsp)`. -/
structure AtD (c : Ctx) (s0 : LS) (L : Nat) (m0 : MachineData) (oc od of : Nat) (s : LS)
    (m : MachineData) : Prop where
  run : JRun c s0 L m0 s m
  op : JOp c s0 oc od of
  mem : s.mem = (s0.mem.read (s0.r.fp + oc)).2.2
  kc : InK (s0.mem.read (s0.r.fp + oc)).1
  c96 : WordAt m.dmem (c.slot 96) 8 (s0.mem.read (s0.r.fp + oc)).1.c0.lane.toNat
  n48 : WordAt m.dmem (c.slot 48) 8 (s0.mem.read (s0.r.fp + oc)).2.1
  rbx : reg m .rbx = BitVec.ofNat 64 (s0.r.fp + od)
  rdi : reg m .rdi = c.ma
  w112 : WordAt m.dmem (c.slot 112) 8 (s0.r.fp + of)

/-- **At `f`'s ensure** (`3901`): `d` read and in `K`; its low lane in RBP. -/
structure AtF (c : Ctx) (s0 : LS) (L : Nat) (m0 : MachineData) (oc od of : Nat) (s : LS)
    (m : MachineData) : Prop where
  run : JRun c s0 L m0 s m
  op : JOp c s0 oc od of
  mem : s.mem = (readD s0.mem (s0.r.fp + oc) (s0.r.fp + od)).2.2
  kc : InK (s0.mem.read (s0.r.fp + oc)).1
  kd : InK (readD s0.mem (s0.r.fp + oc) (s0.r.fp + od)).1
  c96 : WordAt m.dmem (c.slot 96) 8 (s0.mem.read (s0.r.fp + oc)).1.c0.lane.toNat
  n48 : WordAt m.dmem (c.slot 48) 8 (s0.mem.read (s0.r.fp + oc)).2.1
  n448 : WordAt m.dmem (c.slot 448) 8 (readD s0.mem (s0.r.fp + oc) (s0.r.fp + od)).2.1
  rbp : reg m .rbp = BitVec.ofNat 64 (readD s0.mem (s0.r.fp + oc) (s0.r.fp + od)).1.c0.lane.toNat
  w112 : WordAt m.dmem (c.slot 112) 8 (s0.r.fp + of)

/-- **At the chunk test** (`3949`): `f` read and in `K`; its low lane at `128(%rsp)`, its count
in R12. -/
structure AtRow (c : Ctx) (s0 : LS) (L : Nat) (m0 : MachineData) (oc od of : Nat) (s : LS)
    (m : MachineData) : Prop where
  run : JRun c s0 L m0 s m
  op : JOp c s0 oc od of
  mem : s.mem = (readF s0.mem (s0.r.fp + oc) (s0.r.fp + od) (s0.r.fp + of)).2.2
  kc : InK (s0.mem.read (s0.r.fp + oc)).1
  kd : InK (readD s0.mem (s0.r.fp + oc) (s0.r.fp + od)).1
  kf : InK (readF s0.mem (s0.r.fp + oc) (s0.r.fp + od) (s0.r.fp + of)).1
  c96 : WordAt m.dmem (c.slot 96) 8 (s0.mem.read (s0.r.fp + oc)).1.c0.lane.toNat
  n48 : WordAt m.dmem (c.slot 48) 8 (s0.mem.read (s0.r.fp + oc)).2.1
  n448 : WordAt m.dmem (c.slot 448) 8 (readD s0.mem (s0.r.fp + oc) (s0.r.fp + od)).2.1
  rbp : reg m .rbp = BitVec.ofNat 64 (readD s0.mem (s0.r.fp + oc) (s0.r.fp + od)).1.c0.lane.toNat
  f128 : WordAt m.dmem (c.slot 128) 8
    (readF s0.mem (s0.r.fp + oc) (s0.r.fp + od) (s0.r.fp + of)).1.c0.lane.toNat
  r12 : reg m .r12 = BitVec.ofNat 64 (readF s0.mem (s0.r.fp + oc) (s0.r.fp + od) (s0.r.fp + of)).2.1

/-! ## Frame words through a read -/

variable {k : Nat} {c : Ctx} {s0 : LS} {L : Nat} {m0 : MachineData}

omit [Host] in
/-- A slot's bytes miss a list of frame ranges each below or above it. -/
theorem slot_not_limW {env : Env} (hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes))
    (hnw : NoWrap (c.R - 8#64) frameBytes) {lim : List (Nat × Nat × Nat)} {o n : Nat}
    (hle : o + 8 + n ≤ frameBytes) (hn : 0 < n)
    (hd : lim.all (fun q ↦ q.1 == 0 && (decide (o + 8 + n ≤ q.2.1) || decide (q.2.2 ≤ o + 8))) = true)
    {p : BitVec 64} (hp : InRange (c.slot o) n p) : ¬ limW env lim p := by
  rintro ⟨q, hq, b, sz, hb, h1, h2⟩
  have hq' := List.all_eq_true.mp hd q hq
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at hq'
  obtain ⟨hq0, hqr⟩ := hq'
  rw [hq0, hb0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  have := slot_range hnw hle hn hp
  omega

omit [Host] in
/-- **A frame word through a read**: a slot off the read's spills `lim`, kept by the ensure (`m`
to `m1'`, above `R`), the store (`m1'` to `m1`, off `lim`) and the rest (`m1` to `st`, above
`R`). -/
theorem word_through {m m1' m1 st : MachineData} {env : Env}
    (hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes)) (hnw : NoWrap (c.R - 8#64) frameBytes)
    {lim : List (Nat × Nat × Nat)} {o n v : Nat} (hle : o + 8 + n ≤ frameBytes) (hn : 0 < n)
    (hd : lim.all (fun q ↦ q.1 == 0 && (decide (o + 8 + n ≤ q.2.1) || decide (q.2.2 ≤ o + 8))) = true)
    (hW : WordAt m.dmem (c.slot o) n v)
    (h1 : ∀ p, InRange c.R walkFrame p → m1'.dmem.get? p = m.dmem.get? p)
    (h2 : ∀ p, InRange (c.R - 8#64) frameBytes p → ¬ limW env lim p →
      m1.dmem.get? p = m1'.dmem.get? p)
    (h3 : ∀ p, InRange c.R walkFrame p → st.dmem.get? p = m1.dmem.get? p) :
    WordAt st.dmem (c.slot o) n v :=
  wordAt_keep hW fun p hp ↦ by
    have ha := E3.slot_above hnw hle hn hp
    rw [h3 p ha, h2 p (E2.frame_of_walk hnw ha) (slot_not_limW hb0 hnw hle hn hd hp), h1 p ha]

/-- **A store leaf's spill through the rest of the read**: the eight bytes the leaf wrote at slot
`o` hold its value `v`'s, kept above `R`. -/
theorem spill_through {m1' m1 st : MachineData} {ex : List Region} {ro : List Nat}
    {ret : BitVec 64} {S : SState} (hm : Match (c.env m1' ex ro ret) S m1) {o : Nat}
    (hle : o + 8 + 8 ≤ frameBytes) {v : Sym} (hw : ∀ i < 8, findWrite 0 (o + 8 + i) S.mem = some (v, i))
    (hnw : NoWrap (c.R - 8#64) frameBytes)
    (h3 : ∀ p, InRange c.R walkFrame p → st.dmem.get? p = m1.dmem.get? p) {x : Nat}
    (hv : v.eval (c.env m1' ex ro ret) = BitVec.ofNat 64 x) (hx : x < 2 ^ 64) :
    WordAt st.dmem (c.slot o) 8 x := by
  have := E3.Set.spill_word hm hle hw
  rw [hv, E1.toNat_ofNat_lt hx] at this
  exact wordAt_keep this fun p hp ↦ h3 p (E3.slot_above hnw hle (by decide) hp)

omit [Host] in
/-- A `u32` value's truncation. -/
theorem truncS_eval [Kraken.Labels] {env : Env} {t : Sym} {a : Nat}
    (h : t.eval env = BitVec.ofNat 64 a) (ha : a < 2 ^ 32) :
    (Sym.un .trunc .W32 t).eval env = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  show (UnOp.apply .trunc .W32 (t.eval env)).toNat = _
  rw [h]
  simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

omit [Host] in
/-- A `u32` register's truncation. -/
theorem trunc_eval [Kraken.Labels] {env : Env} {r : Reg64} {a : Nat}
    (h : env.regs r = BitVec.ofNat 64 a) (ha : a < 2 ^ 32) :
    (Sym.un .trunc .W32 (.reg r)).eval env = BitVec.ofNat 64 a :=
  truncS_eval (t := .reg r) h ha

/-- The machine with RDI the `Mem` matches `sMa`. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.sMa_match {s : LS} {m : MachineData}
    (h : On c s L m) (hr : reg m .rdi = c.ma) : Match (c.env m [] [] 0) sMa m := by
  refine h.handler_match (regs := [(.rdi, .ptr 2 0)]) (ws := []) (al := []) (labs := [])
    (bd := []) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) ?_
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
  intro p hp
  simp only [List.mem_singleton] at hp
  subst hp
  exact hr.trans ((eval_ptr (c.env_base_fixed m [] [] 0 (j := 2) rfl) 0).trans
    (BitVec.add_zero _)).symm

omit [Host] in
/-- Two 64-bit numbers' `or` is zero exactly when both are. -/
theorem or_ofNat_zero {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a ||| BitVec.ofNat 64 b = 0#64) ↔ (a = 0 ∧ b = 0) := by
  rw [BitVec.or_eq_zero_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' := congrArg BitVec.toNat h1
    have h2' := congrArg BitVec.toNat h2
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha] at h1'
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb] at h2'
    exact ⟨h1', h2'⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

omit [Host] in
/-- **The `K` test's value**: `(x ∨ y) = 0` of two lanes. -/
theorem orZero_eval [Kraken.Labels] {env : Env} {a b : Sym} {x y : LeanVM.Parameters.K}
    (ha : a.eval env = BitVec.ofNat 64 x.lane.toNat) (hb : b.eval env = BitVec.ofNat 64 y.lane.toNat) :
    (SBool.cmp .eq .W64 (.bin .or .W64 a b) (.lit 0)).eval env = decide (x = 0 ∧ y = 0) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .or .W64 (a.eval env) (b.eval env)) (BitVec.ofNat 64 0) = _
  rw [ha, hb]
  simp only [K_eq_zero_iff, CmpOp.apply, BinOp.apply, low_W64, ext_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, show BitVec.ofNat 64 0 = 0#64 from rfl,
    or_ofNat_zero x.lane.toNat_lt y.lane.toNat_lt]

/-! ## The `K` test -/

/-- **A `NotInK` error**: from the loop at `s` at the fault's block `iE` (a `Step` from the entry, the fixed locals kept), where the model fails with `f`: `ExecError::new` (`wE`, `ErrCallLeaf`, the
program from `40(%rsp)`, tag `2`) and the error exit (`wEr`): `OpPost`'s error branch. -/
theorem k_err (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewAllocSpec c.rt c.S)
    (hbaby : BabyBlocksPos) (h0 : On c s0 L m0) {op : Op} {s : LS}
    {SE : SState} {iE jE : Nat} {lim : List (Nat × Nat × Nat)} {lvr : List Leaf}
    (wE : run code jt [] iE sNone = some [⟨[], SE, .call execErrorNewLabel jE⟩])
    (hE : ErrCallLeaf SE 40 2 lim)
    (wEr : run code jt [7658] jE (errRetS true) = some lvr)
    (hEr : ((run code jt [7658] jE (errRetS true)).getD []).all errRetLeaf = true)
    {f : Fault} (hrun' : ProverAsm.Model.Execute.runOp c.plan s0.ks s0.mem s0.r op = .error f) {st1 : MachineState}
    (hpc1 : st1.pc = Host.addrOf (k + iE)) (hon1 : On c s L st1.data) (hst1 : Step c s0 s [] m0 st1.data) (hk1 : KeepsSlots c m0 st1.data)
    (htf : 2 = SegWalk.faultTag f := by rfl) :
    Eventually (step1 Host.exe) (OpPost c k s0 L op m0) st1 := by
  set env1 := c.env st1.data [] [] (Host.addrOf (k + jE)).toBitVec with henv1
  have hwf1 : env1.WFRo := hon1.env_wf (by simp) (by simp) (by simp)
  have hm1' : Match env1 sNone st1.data :=
    hon1.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
  refine walk_then hpl wE hwf1 ⟨rfl, trivial⟩ hpc1 hm1' ⟨fun st2 ⟨hm2, _, hpc2⟩ ↦ ?_, trivial⟩
  refine (err_exit hpl hS hbaby hE (by decide) (by decide) (by decide) wEr hEr
    (st0 := st1) hon1 hm2 hpc2 (hon1.slot (w := (40, 8, c.ph.program.toNat))
      (by simp [slotWords]))).mono ?_
  rintro st (⟨hpc3, kl, s', eb, hon3, hstep3, herrAt, hfresh, -⟩ | hst3)
  · exact .inl ⟨fun p hp ↦ (kl p (.inl hp)).trans (hk1 p hp),
      .inr (.inr ⟨hpc3, s', eb, f, hon3, Step.trans h0 hon1 hst1 hstep3, herrAt.congr htf, hfresh, hrun'⟩)⟩
  · exact .inr (hst3.with ⟨f, hrun'⟩)

/-- **A `K` test**: from the loop at `s` at `m` (a `Step` from the entry, the fixed locals kept), the walk `wK` from `iK` goes to the fault's block `iE` (conditions `cE`) or to `iN` (conditions `cN`), at a leaf
`S` that wrote nothing. -/
theorem k_branch {R : MachineState → Prop} (hpl : Placed ExecuteMem.code k) (h0 : On c s0 L m0) {s : LS} {m : MachineData}
    (hon : On c s L m) (hst : Step c s0 s [] m0 m) (hk : KeepsSlots c m0 m)
    {Sin S : SState} {cE cN : List (SBool × Bool)} {iK iE iN : Nat} (hmS : Match (c.env m [] [] 0) Sin m)
    (wK : run code jt [iE, iN] iK Sin = some [⟨cE, S, .at iE⟩, ⟨cN, S, .at iN⟩])
    (hS0 : S.mem = [] ∧ S.reg .rsp = some (.ptr 0 8))
    (bad : ∀ st1 : MachineState, st1.pc = Host.addrOf (k + iE) → CondsOk (c.env m [] [] 0) cE → st1.data.dmem = m.dmem →
      On c s L st1.data → Step c s0 s [] m0 st1.data → KeepsSlots c m0 st1.data → Eventually (step1 Host.exe) R st1)
    (cont : ∀ st1 : MachineState, st1.pc = Host.addrOf (k + iN) → CondsOk (c.env m [] [] 0) cN →
      Match (c.env m [] [] 0) S st1.data → On c s L st1.data → st1.data.dmem = m.dmem →
      Step c s0 s [] m0 st1.data → KeepsSlots c m0 st1.data → Eventually (step1 Host.exe) R st1) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + iK)⟩ := by
  have hwf : (c.env m [] [] 0).WFRo := hon.env_wf (by simp) (by simp) (by simp)
  -- A leaf that wrote nothing: the loop, the step and the locals as at `m`.
  have quiet : ∀ st1 : MachineState, Match (c.env m [] [] 0) S st1.data →
      On c s L st1.data ∧ st1.data.dmem = m.dmem ∧ Step c s0 s [] m0 st1.data ∧
        KeepsSlots c m0 st1.data := by
    intro st1 hm1
    have hd : st1.data.dmem = m.dmem := hm1.dmem_eq_ro hwf hS0.1
    have hon1 : On c s L st1.data := hon.congr hd (E4.Deref.Tail.rsp_R hm1 hS0.2 |>.trans hon.rsp.symm) hm1.df
    refine ⟨hon1, hd, Step.trans h0 hon hst (Step.of_fixed hon (fun p hp ↦ by rw [hd]; exact hp)
      (W := fun _ ↦ False) (fun p _ ↦ by rw [hd]) (fun _ hp ↦ hp.elim)), fun p hp ↦ ?_⟩
    rw [hd]; exact hk p hp
  refine walk_then hpl wK hwf ⟨trivial, trivial, trivial⟩ rfl hmS
    ⟨fun st1 ⟨hm1, hc1, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, hc1, hpc1⟩ ↦ ?_, trivial⟩
  · obtain ⟨hon1, hd1, hst1, hk1⟩ := quiet st1 hm1
    exact bad st1 hpc1 hc1 hd1 hon1 hst1 hk1
  · obtain ⟨hon1, hd1, hst1, hk1⟩ := quiet st1 hm1
    exact cont st1 hpc1 hc1 hm1 hon1 hd1 hst1 hk1

end

end ProverX64V3Clmul.Execute.WalkMem.E3.Jump
