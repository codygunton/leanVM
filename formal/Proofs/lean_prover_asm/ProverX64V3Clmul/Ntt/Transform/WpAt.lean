module

public import ProverX64V3Clmul.Ntt.Transform.TpTls
import all ProverX64V3Clmul.Ntt.Transform.GaWalks
public meta import ProverX64V3Clmul.Ntt.Transform.TpTls
public meta import ProverX64V3Clmul.Ntt.Transform.GaCuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Transform
import ProverAsm.Heavy

/-!
# `transform`: a gathered pass whose source is in the window

After a transpose, or after a first pass that reads the lanes, the source of every gathered pass is in the window: the
window's first block (tag `1`), or its replicas (tag `0`). `Call.WAt` is the facts of a cut of such a pass from its
first layer `s`, in a run whose calls may have released memory. The facts on memory are a predicate `M` that the
code's own writes keep (`Call.Stable`).

- `Call.wEdge`: an edge between two cuts of the pass.
- `Call.s439t`: 439 to 461 after a transpose, the first layer `start` and the tag `1`.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- **The plan's numbers** in the ghosts that a gathered pass reads. -/
structure Call.PlanW (c : Call) (g : Nat → BitVec 64) : Prop where
  rows : (g 20).toNat = 2 ^ (c.a.N - c.a.start)
  logD : (g 21).toNat = c.a.N
  deep : (g 22).toNat = planDeep c.a.N c.a.numNtts c.a.start
  parLog : (g 23).toNat = planParLog c.T c.a.N
  l2 : (g 24).toNat = 2 ^ 17 / c.a.numNtts
  floor : (g 25).toNat = max (planParLog c.T c.a.N) (c.a.N - planDeep c.a.N c.a.numNtts c.a.start)
  deepStart : (g 26).toNat = planDeepStart c.T c.a.N c.a.numNtts c.a.start
  maxG : (g 27).toNat = planFit (2 ^ 17) c.a.numNtts
  num : (g 29).toNat = c.a.numNtts

variable {c : Call} {it : BitVec 64} {s t : Nat} {g g' : Nat → BitVec 64} {d d' : MachineData}

omit [Kraken.Labels] in
/-- The plan's numbers for ghosts that agree below `30`. -/
theorem Call.PlanW.congr (h : c.PlanW g) (hg : ∀ j < 30, g' j = g j) : c.PlanW g' where
  rows := (congrArg BitVec.toNat (hg 20 (by decide))).trans h.rows
  logD := (congrArg BitVec.toNat (hg 21 (by decide))).trans h.logD
  deep := (congrArg BitVec.toNat (hg 22 (by decide))).trans h.deep
  parLog := (congrArg BitVec.toNat (hg 23 (by decide))).trans h.parLog
  l2 := (congrArg BitVec.toNat (hg 24 (by decide))).trans h.l2
  floor := (congrArg BitVec.toNat (hg 25 (by decide))).trans h.floor
  deepStart := (congrArg BitVec.toNat (hg 26 (by decide))).trans h.deepStart
  maxG := (congrArg BitVec.toNat (hg 27 (by decide))).trans h.maxG
  num := (congrArg BitVec.toNat (hg 29 (by decide))).trans h.num

omit [Kraken.Labels] in
/-- The plan's numbers after a transpose. -/
theorem Call.PlanT.planW (h : c.PlanT g) : c.PlanW g :=
  ⟨h.rows, h.logD, h.deep, h.parLog, h.l2, h.floor, h.deepStart, h.maxG, h.num⟩

omit [Kraken.Labels] in
/-- The plan's numbers for a first pass that reads the lanes. -/
theorem Call.PlanAt.planW (h : c.PlanAt g) : c.PlanW g := by
  obtain ⟨h20, h21, h22, h23, h24, h25, h26, h27, h29, -⟩ := h
  exact ⟨h20, h21, h22, h23, h24, h25, h26, h27, h29⟩

/-- **The facts at a cut of a pass** from the layer `s` (ghost `80`) whose source's tag is `t` (ghost `82`): the
direction flag clear, the plan's numbers, `IN_TASK`'s address, the stack argument's place, and the thread's block (ghost
`30`). -/
structure Call.WAt (c : Call) (it : BitVec 64) (s t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  df : d.df = false
  plan : c.PlanW g
  layer : g 80 = BitVec.ofNat 64 s
  addr : g 81 = it
  tag : g 82 = BitVec.ofNat 64 t
  stk : g 17 + 632#64 = g 19
  tls : g 30 + addrOf inTaskDtpoffLabel = g 81

/-- The facts for ghosts that agree below `83`. -/
theorem Call.WAt.congr (h : c.WAt it s t g d) (hg : ∀ j < 83, g' j = g j) (hdf : d'.df = d.df) :
    c.WAt it s t g' d' where
  df := hdf.trans h.df
  plan := h.plan.congr fun j hj => hg j (by omega)
  layer := (hg 80 (by decide)).trans h.layer
  addr := (hg 81 (by decide)).trans h.addr
  tag := (hg 82 (by decide)).trans h.tag
  stk := by rw [hg 17 (by decide), hg 19 (by decide)]; exact h.stk
  tls := by rw [hg 30 (by decide), hg 81 (by decide)]; exact h.tls

/-- **A predicate on memory that the code's own writes keep.** -/
def Call.Stable (c : Call) (it : BitVec 64) (M : DataMem → Prop) : Prop :=
  ∀ d d', M d → Kept d d' → SameOutside d d' (c.WD it) → M d'

end

/-- **At cut `B`** of a gathered pass, for some ghosts, in a run whose calls may have released the bytes `R`: the facts
`P` on the ghosts and the machine, `M` on memory. -/
def Call.LandsM [Host] (c : Call) (k : Nat) (R : BitVec 64 → Prop) (M : DataMem → Prop) (B : Cut2)
    (P : (Nat → BitVec 64) → MachineData → Prop) (s : MachineState) : Prop :=
  c.LandsR k R B P s ∧ M s.data.dmem

end

public section

section
variable [Host] {k : Nat} {c : Call} {it : BitVec 64} {s t : Nat} {M : DataMem → Prop} {R : BitVec 64 → Prop}

/-- The frame's base and the source's record in the ghosts. -/
theorem fixed_vals {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) A P g st (rtRel R)) :
    g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz ∧ g 8 = reg c.m0 .r8 :=
  ⟨by rw [← hA.fixed.base, BitVec.add_sub_cancel], hA.fixed.regs .r8⟩

/-- A walk's writes from a cut of the pass are the code's own. -/
theorem Call.wd_writes {A : Cut2} (hAr : A.rs = gaRs) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st s1 : MachineState} {S : SState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) A P g st (rtRel R)) (h81 : g 81 = it)
    (hm : Match (A.envAt k g st.data) S s1.data) (hw : writesWithin S dirtyG = true) :
    SameOutside st.data.dmem s1.data.dmem (c.WD it) := by
  obtain ⟨h17, h8⟩ := fixed_vals hA
  exact (hm.sameOutside_within hA.wf hw).mono fun a ha => Call.wd_of_lim (k := k) hAr h17 h8 h81 ha

/-- **An edge between two cuts of a pass**, under `σ` that names ghosts from `83` on. -/
theorem Call.wEdge {A B : Cut2} (hAr : A.rs = gaRs) (hBr : B.rs = gaRs) (hBa : B.aliases = gaA) (hBb : B.bounds = [])
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st s1 : MachineState} {S : SState}
    (hM : c.Stable it M) (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) A P g st (rtRel R))
    (hD : c.WAt it s t g st.data) (hd : M st.data.dmem) (hm : Match (A.envAt k g st.data) S s1.data)
    (hpc : s1.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} (hok : edgeOk2 σ A B 8 S dirtyG = true)
    (hcov : (A.dirty ++ dirtyG).all (covered σ [] A B) = true) (hσ : σ.all (fun q => decide (83 ≤ q.1)) = true)
    (hP : c.WAt it s t (gOf σ (A.envAt k g st.data)) s1.data → P' (gOf σ (A.envAt k g st.data)) s1.data) :
    At2 k c.m0 fsz c.Out (fun _ _ => False) B P' (gOf σ (A.envAt k g st.data)) s1 (rtRel R) ∧ M s1.data.dmem := by
  have hw : writesWithin S dirtyG = true := by
    have := hok
    simp only [edgeOk2, Bool.and_eq_true] at this
    exact this.1.1.2
  have hD' : c.WAt it s t (gOf σ (A.envAt k g st.data)) s1.data :=
    hD.congr (fun j hj => gOf_lt hσ (A.envAt k g st.data) hj) hm.df
  exact ⟨hA.next hm hpc hok (fresh2_none (by rw [hBr]; decide)) (ga_alias hBr hBa hD'.stk)
    (fun q hq => by rw [hBb] at hq; cases hq)
    (fun a ha => covered_cov (ex := []) (H' := fun _ => False) (fun _ _ => rfl) hcov (fun _ h => h) a ha) (hP hD'),
    hM _ _ hd (hm.kept_ro hA.wf) (Call.wd_writes hAr hA hD.addr hm hw)⟩

/-- **A cut with its words restated**: the machine holds each word of `ws`. -/
theorem at2_reword {A : Cut2} {ws : List Write} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) A P g st (rtRel R))
    (hw : ∀ w ∈ ws, ∀ i < w.n, st.data.dmem.get? ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (NativeRustcX64.Sym.byteOf (w.v.eval (A.envAt k g st.data)) i)) :
    At2 k c.m0 fsz c.Out (fun _ _ => False) { A with words := ws } P g st (rtRel R) := by
  have hm := hA.m
  exact ⟨hA.pc, hA.fixed, ⟨hA.wf.noWrap, hA.wf.mapped, hA.wf.disjointOf⟩, { hm with known := hw }, hA.kept, hA.frame,
    hA.outer, hA.born, hA.p⟩

/-! ## 439 to 461 after a transpose -/

sym_walk w439t := run AdditiveNttF64Transform.code jt gCuts c439t.i c439t.S

/-- `IN_TASK`'s address as 439 computes it from RAX. -/
@[expose] def itA : Sym := .bin .add .W64 (.var 47) (.label inTaskDtpoffLabel)

/-- `c461k` with the word at `(%rsp)` as the code of 439 writes it. -/
@[expose] def c461m : Cut2 :=
  { c461k with words := c461k.words.map fun w => if w.r = 0 ∧ w.off = 8 then ⟨0, 8, 8, itA⟩ else w }

/-- The edge into the first pass's head: the first layer and the tag `1`. -/
@[expose] def σ461t : List (Nat × Sym) := [(80, .var 2), (82, .lit 1)]

omit [Host] in
theorem w439t_0 : edgeOk2 σ461t c439t c461m 8 w439t.S0 dirtyG = true := by
  decide +kernel

omit [Host] in
theorem w439t_cov : (c439t.dirty ++ dirtyG).all (covered σ461t [] c439t c461m) = true := by
  decide +kernel

omit [Host] in
/-- The word at `(%rsp)` is `c461k`'s only word there. -/
theorem c461k_word : ∀ w ∈ c461k.words, w.r = 0 ∧ w.off = 8 → w = ⟨0, 8, 8, .var 81⟩ := by
  decide +kernel

omit [Host] in
/-- `σ461t`'s ghosts. -/
theorem σ461t_vals [Kraken.Labels] (E : Env) : gOf σ461t E 80 = E.vars 2 ∧ gOf σ461t E 82 = 1#64 ∧
    ∀ j, j ≠ 80 → j ≠ 82 → gOf σ461t E j = E.vars j := by
  refine ⟨rfl, rfl, fun j h1 h2 => gOf_none ?_ E⟩
  have e1 : (j == 80) = false := beq_eq_false_iff_ne.mpr h1
  have e2 : (j == 82) = false := beq_eq_false_iff_ne.mpr h2
  simp only [σ461t, List.lookup, e1, e2]

/-- `c461m` is `c461k` where the ghost `81` is the address in the word. -/
theorem Call.at461m {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c461m P g st (rtRel R))
    (h : g 47 + addrOf inTaskDtpoffLabel = g 81) :
    At2 k c.m0 fsz c.Out (fun _ _ => False) c461k P g st (rtRel R) := by
  refine at2_reword (ws := c461k.words) hA fun w hw i hi => ?_
  have hx := hA.m.known (if w.r = 0 ∧ w.off = 8 then ⟨0, 8, 8, itA⟩ else w) (List.mem_map_of_mem hw)
  by_cases hc : w.r = 0 ∧ w.off = 8
  · obtain rfl := c461k_word w hw hc
    have he : itA.eval (c461m.envAt k g st.data) = g 81 := by
      show BinOp.apply .add .W64 (g 47) (addrOf inTaskDtpoffLabel) = _
      rw [← h]
      simp only [BinOp.apply, low_W64, ext_W64]
    have hy := hx i hi
    change st.data.dmem.get? ((c461m.envAt k g st.data).base 0 + BitVec.ofNat 64 (8 + i)) =
      some (NativeRustcX64.Sym.byteOf (itA.eval (c461m.envAt k g st.data)) i) at hy
    rw [he] at hy
    exact hy
  · rw [ite_eq_right hc] at hx
    exact hx i hi

omit [Host] in
/-- The directive of `c461m`. -/
theorem c461m_i : c461m.i = 461 := rfl

omit [Host] in
/-- The writes of 439's walk. -/
theorem w439t_w : writesWithin w439t.S0 dirtyG = true := by
  have := w439t_0
  simp only [edgeOk2, Bool.and_eq_true] at this
  exact this.1.1.2

/-- **The facts at 461** from those at 439. -/
theorem Call.TiledAt.at461 (hp : Pre c) {g : Nat → BitVec 64} {st : MachineState} {d : MachineData}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c439t (fun g d => c.TiledAt it g d ∧ g 47 = g 30) g st (rtRel R))
    (hdf : d.df = st.data.df) :
    c.WAt it c.a.start 1 (gOf σ461t (c439t.envAt k g st.data)) d ∧
      (gOf σ461t (c439t.envAt k g st.data) 17).toNat % 16 = 8 ∧
      gOf σ461t (c439t.envAt k g st.data) 47 + addrOf inTaskDtpoffLabel =
        gOf σ461t (c439t.envAt k g st.data) 81 := by
  obtain ⟨hT, h47⟩ := hA.p
  obtain ⟨h80, h82, hlo⟩ := σ461t_vals (c439t.envAt k g st.data)
  obtain ⟨h17, -⟩ := fixed_vals hA
  obtain ⟨_, _, -, -, -, hrcx, -⟩ := hp.args
  have h2 : g 2 = BitVec.ofNat 64 c.a.start :=
    ofNat_of_toNat ((congrArg BitVec.toNat (hA.fixed.regs .rcx)).trans hrcx)
  refine ⟨⟨hdf.trans hT.df, hT.plan.planW.congr fun j hj => hlo j (by omega) (by omega), h80.trans h2,
    (hlo 81 (by decide) (by decide)).trans hT.addr, h82, ?_, ?_⟩, ?_, ?_⟩
  · rw [hlo 17 (by decide) (by decide), hlo 19 (by decide) (by decide)]
    exact hT.stk
  · rw [hlo 30 (by decide) (by decide), hlo 81 (by decide) (by decide)]
    exact hT.tls
  · rw [hlo 17 (by decide) (by decide), show (c439t.envAt k g st.data).vars 17 = g 17 from rfl, h17]
    exact fbase_mod hp.align
  · rw [hlo 47 (by decide) (by decide), hlo 81 (by decide) (by decide)]
    exact (congrArg (· + addrOf inTaskDtpoffLabel) h47).trans hT.tls

/-- **The edge from 439's walk to `c461m`.** -/
theorem Call.edge439t (hp : Pre c) {g : Nat → BitVec 64} {st s1 : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c439t (fun g d => c.TiledAt it g d ∧ g 47 = g 30) g st (rtRel R))
    (hm : Match (c439t.envAt k g st.data) w439t.S0 s1.data) (hpc : s1.pc = Host.addrOf (k + c461m.i)) :
    At2 k c.m0 fsz c.Out (fun _ _ => False) c461m (c.WAt it c.a.start 1)
      (gOf σ461t (c439t.envAt k g st.data)) s1 (rtRel R) := by
  obtain ⟨hD, hal, -⟩ := Call.TiledAt.at461 hp hA hm.df
  exact hA.next (B := c461m) hm hpc w439t_0 (fresh2_none (by decide)) (ga_alias (B := c461m) rfl rfl hD.stk)
    (fun q hq => c461_bounds (k := k) (d := s1.data) hal q hq)
    (fun a ha => covered_cov (ex := []) (H' := fun _ => False) (fun _ _ => rfl) w439t_cov (fun _ h => h) a ha) hD

/-- **439 to 461 after a transpose**: the first pass's head, from the layer `start`, its source in the window's first
block. -/
theorem Call.s439t (hp : Pre c) (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hM : c.Stable it M)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c439t (fun g d => c.TiledAt it g d ∧ g 47 = g 30) g st (rtRel R))
    (hd : M st.data.dmem) :
    Eventually (step1 Host.exe) (c.LandsM k R M c461k (c.WAt it c.a.start 1)) st := by
  refine At2.walk (cuts := gCuts) (jt := jt) hk hA w439t ⟨trivial, trivial⟩ ⟨fun s1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hpc' : s1.pc = Host.addrOf (k + 461) := hpc
  have hB := Call.edge439t hp hA hm (by rw [c461m_i]; exact hpc')
  exact .done _ ⟨⟨_, Call.at461m hB (Call.TiledAt.at461 (d := s1.data) hp hA hm.df).2.2⟩,
    hM _ _ hd (hm.kept_ro hA.wf) (Call.wd_writes rfl hA hA.p.1.addr hm w439t_w)⟩

end

end

#guard_axioms Call.wEdge
#guard_axioms Call.s439t

end ProverX64V3Clmul.Ntt.Transform
