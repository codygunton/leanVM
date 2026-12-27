module

public import ProverX64V3Clmul.Ntt.Transform.TpCall
public import ProverX64V3Clmul.Ntt.Transform.GaShare
import all ProverX64V3Clmul.Ntt.Transform.TpWalks
import ProverAsm.Heavy

/-!
# `transform`: from the transpose's `__tls_get_addr`'s return to its dispatch's edges

- `Call.TpAt`: the facts from 291 on. Memory and the runtime are as on the passes' path (`Call.MemAt`).
- `Call.at291k`: the `IN_TASK` byte is a region of the cut, and it is `0`.
- `Call.s291`: 291 to 418 or 305. The code finds `IN_TASK`'s byte `0` and writes `1`, then finds `TOPOLOGY`'s `Once`
  word `0`. It takes the inline path for fewer than two tasks (299) or one thread (303), else the pool's.
- `Call.s418`: 418 to 424, the inline call. There is a task, so the way out at 425 is not taken.
- `Call.to_transpose` joins them: the machine is at 424 (`Call.InlT`), or at 305 (`Call.PoolT`). Neither the task
  closure nor the pool's code is run.
- `Call.InlT.args`, `Call.InlT.rt`, `Call.PoolT.pool`: the call's registers, the runtime and the pool at the edges.

**What the edges still need.** The closure's contract is `Transpose.TlmSpec`. Of its precondition `TlmPre` the first
fact that no statement here gives is `TlsAt`: the 16 bytes of `SCRATCH`'s `tls_index` (`scratchTlsIndexLabel`) mapped,
not wrapping around, its offset word `0`. The pool's path needs `DrainSpec` and a `JobSpec` of the same closure, whose
claims read the same `tls_index`.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

set_option Elab.async false

@[expose] public section

/-! ## The facts from 291 on -/

section
variable [Kraken.Labels]

/-- **The facts from 291 on**: memory and the runtime after the call, the plan's numbers, the closure's values, and
`IN_TASK`'s address the thread's block and the byte's offset. -/
structure Call.TpAt (c : Call) (Sc : Nat) (it : BitVec 64) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  mem : c.MemAt Sc it g d
  plan : c.PlanT g
  tlm : Tlm g c.a.numNtts c.a.nLanes (c.a.N - c.a.start) c.a.msg.length c.a.w c.a.msgPtr
  tls : g 30 + addrOf inTaskDtpoffLabel = g 81

/-- The transpose's tasks: the message's rows by a tile's. -/
def Call.tpTasks (c : Call) : Nat :=
  2 ^ (c.a.N - c.a.start) / ProverAsm.Model.Ntt.tileRows c.a.numNtts (2 ^ (c.a.N - c.a.start))

/-- **On the inline path**: fewer than two tasks, or one thread. -/
def Call.InlT (c : Call) (Sc : Nat) (it : BitVec 64) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  c.TpAt Sc it g d ∧ (c.tpTasks < 2 ∨ c.T ≤ 1)

/-- **On the pool's path**: two tasks and two threads or more. -/
def Call.PoolT (c : Call) (Sc : Nat) (it : BitVec 64) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  c.TpAt Sc it g d ∧ 2 ≤ c.tpTasks ∧ 2 ≤ c.T

omit [Kraken.Labels] in
/-- There is a task: a tile has at most the message's rows. -/
theorem Call.tpTasks_pos (c : Call) : 0 < c.tpTasks := by
  have h0 : 0 < ProverAsm.Model.Ntt.tileRows c.a.numNtts (2 ^ (c.a.N - c.a.start)) :=
    Nat.lt_min.mpr ⟨Nat.two_pow_pos _, Nat.two_pow_pos _⟩
  have h1 : ProverAsm.Model.Ntt.tileRows c.a.numNtts (2 ^ (c.a.N - c.a.start)) ≤ 2 ^ (c.a.N - c.a.start) :=
    Nat.min_le_right _ _
  exact Nat.div_pos h1 h0

end

section
variable [Host] {k : Nat} {c : Call} {Sc : Nat} {it : BitVec 64}

/-! ## 291 with the `IN_TASK` byte -/

/-- The stack argument's alias at a cut of the plan, on the ghosts. -/
theorem base_stk {A : Cut2} (hAl : BaseLike A) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {s : MachineState} (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) A P g s (rtRel c.σ.own)) :
    g 17 + 632#64 = g 19 := by
  have b0 : (A.envAt k g s.data).base 0 = g 17 :=
    Env.base_eq (regions_at (A := A) (r := 0) (j := 17) (n := fsz + 8) (by rw [hAl.rs]; rfl))
  have b6 : (A.envAt k g s.data).base 6 = g 19 :=
    Env.base_eq (regions_at (A := A) (r := 6) (j := 19) (n := 8) (by rw [hAl.rs]; rfl))
  have hal : (A.envAt k g s.data).base 0 + BitVec.ofInt 64 632 = (A.envAt k g s.data).base 6 + BitVec.ofInt 64 0 :=
    hA.m.aliases (.ptr 0 632) 6 0 (by unfold Cut2.S; rw [hAl.aliases, hAl.bounds]; rfl)
  rw [b0, b6, show BitVec.ofInt 64 632 = 632#64 from rfl, show BitVec.ofInt 64 0 = 0#64 from rfl,
    BitVec.add_zero] at hal
  exact hal

/-- **The aliases** of a cut from 291 on: the stack argument's and `IN_TASK`'s address. -/
theorem tp_alias {B : Cut2} (hBr : B.rs = gaRs) (hBa : B.aliases = tpA) {g : Nat → BitVec 64} {d : MachineData}
    (h : g 17 + 632#64 = g 19) (ht : g 30 + addrOf inTaskDtpoffLabel = g 81) :
    ∀ q ∈ B.aliases, q.1.eval (B.envAt k g d) = (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  have b0 : (B.envAt k g d).base 0 = g 17 := Env.base_eq (regions_at (j := 17) (n := fsz + 8) (by rw [hBr]; rfl))
  have b6 : (B.envAt k g d).base 6 = g 19 := Env.base_eq (regions_at (j := 19) (n := 8) (by rw [hBr]; rfl))
  have b7 : (B.envAt k g d).base 7 = g 81 := Env.base_eq (regions_at (j := 81) (n := 1) (by rw [hBr]; rfl))
  rw [hBa] at hq
  simp only [tpA, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · show (B.envAt k g d).base 0 + BitVec.ofInt 64 632 = (B.envAt k g d).base 6 + BitVec.ofInt 64 0
    rw [b0, b6, show BitVec.ofInt 64 632 = 632#64 from rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact h
  · show BinOp.apply .add .W64 (g 30) (addrOf inTaskDtpoffLabel) = (B.envAt k g d).base 7 + BitVec.ofInt 64 0
    rw [b7, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact ht

/-- **A cut with the `IN_TASK` byte known `0`**, from the cut without. -/
theorem Call.knowByte {A : Cut2} (h7 : A.rs[7]? = some (81, 1)) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) A P g s (rtRel c.σ.own)) (hz : s.data.dmem.get? (g 81) = some 0) :
    At2 k c.m0 fsz c.Out (fun _ _ => False) { A with words := A.words ++ [⟨7, 0, 1, .lit 0⟩] } P g s
      (rtRel c.σ.own) := by
  have hm := hA.m
  refine ⟨hA.pc, hA.fixed, ⟨hA.wf.noWrap, hA.wf.mapped, hA.wf.disjointOf⟩,
    { hm with known := fun w hw i hi => ?_ }, hA.kept, hA.frame, hA.outer, hA.born, hA.p⟩
  have hw' : w ∈ A.words ++ [⟨7, 0, 1, .lit 0⟩] := hw
  rcases List.mem_append.mp hw' with h | h
  · exact hm.known w h i hi
  · have hw1 : w = ⟨7, 0, 1, .lit 0⟩ := List.mem_singleton.mp h
    subst hw1
    have hi1 : i < 1 := hi
    obtain rfl : i = 0 := by omega
    have b7 : (A.envAt k g s.data).base 7 = g 81 := Env.base_eq (regions_at (j := 81) (n := 1) h7)
    show s.data.dmem.get? ((A.envAt k g s.data).base 7 + BitVec.ofNat 64 0) = some (byteOf (BitVec.ofNat 64 0) 0)
    rw [b7, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hz]
    rfl

omit [Host] in
/-- `σ291`'s ghosts. -/
theorem σ291_vals [Kraken.Labels] (E : Env) :
    gOf σ291 E 81 = BinOp.apply .add .W64 (E.vars 30) (addrOf inTaskDtpoffLabel) ∧
      ∀ j, j ≠ 81 → gOf σ291 E j = E.vars j := by
  refine ⟨rfl, fun j hj => gOf_none ?_ E⟩
  have h : (j == 81) = false := by simpa using hj
  simp only [σ291, List.lookup, h]

/-- **291 with the `IN_TASK` byte a region**, known `0`: `it` is the byte's address, the thread's block `tb` and the
byte's offset. No code is run. -/
theorem Call.at291k (hit : c.ItOk it) {tb : BitVec 64} (he : it = tb + addrOf inTaskDtpoffLabel) {s : MachineState}
    (hA : c.Lands k c291 (c.P291 Sc tb) s) (hb : WordAt s.data.dmem it 1 0) : c.Lands k c291k (c.TpAt Sc it) s := by
  obtain ⟨g, hA⟩ := hA
  obtain ⟨h81, hlo⟩ := σ291_vals (c291.envAt k g s.data)
  have hP := hA.p
  have e81 : gOf σ291 (c291.envAt k g s.data) 81 = it := by
    have h30 : (c291.envAt k g s.data).vars 30 = tb := hP.tb
    rw [h81, h30, he]
    simp only [BinOp.apply, low_W64, ext_W64]
  have hstk : gOf σ291 (c291.envAt k g s.data) 17 + 632#64 = gOf σ291 (c291.envAt k g s.data) 19 := by
    rw [hlo 17 (by decide), hlo 19 (by decide)]
    exact base_stk (A := c291) ⟨rfl, rfl, rfl, rfl⟩ hA
  have htls : gOf σ291 (c291.envAt k g s.data) 30 + addrOf inTaskDtpoffLabel = gOf σ291 (c291.envAt k g s.data) 81 := by
    rw [e81, hlo 30 (by decide), he]
    exact congrArg (· + addrOf inTaskDtpoffLabel) hP.tb
  have hT : c.TpAt Sc it (gOf σ291 (c291.envAt k g s.data)) s.data :=
    ⟨⟨hP.df, e81, hstk, fun p hq => hP.mem p fun h => hq (h.imp_left Or.inl), hP.rt⟩,
      hP.plan.congr fun j hj _ => hlo j (by omega),
      hP.tlm.congr fun j hj => hlo j ((by decide : ∀ j ∈ [31, 62, 63, 64, 65, 66, 67, 68, 69, 78, 79], j ≠ 81) j hj),
      htls⟩
  have hfr : Fresh2 c.m0 s.data c.Out c291b (gOf σ291 (c291.envAt k g s.data)) 7 :=
    fresh_byte (A := c291) (B := c291b) (σ := σ291) hA rfl rfl rfl (List.mem_singleton_self 7)
      (gOf_ok σ291 (c291.envAt k g s.data)) c291b_inh e81 hit.1 hb.1
  have hB : At2 k c.m0 fsz c.Out (fun _ _ => False) c291b (c.TpAt Sc it) (gOf σ291 (c291.envAt k g s.data)) s
      (rtRel c.σ.own) :=
    next_cov (A := c291) (B := c291b) (σ := σ291) (S := c291.S) hA hA.m hA.pc c291b_ok c291b_cov hfr
      (tp_alias (B := c291b) rfl rfl hstk htls) (fun _ hx => absurd hx List.not_mem_nil) hT
  have hz : s.data.dmem.get? (gOf σ291 (c291.envAt k g s.data) 81) = some 0 := by
    have h0 : s.data.dmem.get? (it + BitVec.ofNat 64 0) = some 0 :=
      ProverX64V3Clmul.Runtime.wordAt_zero_iff.mp hb 0 (by decide)
    rw [e81]
    rwa [show it + BitVec.ofNat 64 0 = it from BitVec.add_zero _] at h0
  exact ⟨_, Call.knowByte (A := c291b) rfl hB hz⟩

/-! ## 291 to the dispatch's edges -/

/-- **A leaf from 291 on**, at `B`, the ghosts kept. -/
theorem Call.tpLeaf (hp : Pre c) (hit : c.ItOk it) {A B : Cut2} (hAr : A.rs = gaRs) (hBr : B.rs = gaRs)
    (hBa : B.aliases = tpA) (hBb : B.bounds = []) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st s : MachineState} {S : SState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) A P g st (rtRel c.σ.own)) (hT : c.TpAt Sc it g st.data)
    (hm : Match (A.envAt k g st.data) S s.data) (hpc : s.pc = Host.addrOf (k + B.i))
    (hok : edgeOk2 [] A B 8 S dirtyG = true) (hcov : (A.dirty ++ dirtyG).all (covered [] [] A B) = true) {Q : Prop}
    (hQ : Q) : c.Lands k B (fun g d => c.TpAt Sc it g d ∧ Q) s := by
  have e : gOf [] (A.envAt k g st.data) = g := funext fun _ => rfl
  refine ⟨gOf [] (A.envAt k g st.data), Call.memEdge (A := A) (B := B) (σ := [])
    (P' := fun g d => c.TpAt Sc it g d ∧ Q) hp hit hAr hBr hBb hA hT.mem hm hpc hok hcov rfl rfl rfl
    (fun hM => ?_) fun hM => ?_⟩
  · rw [e] at hM ⊢
    exact tp_alias hBr hBa hM.stk hT.tls
  · rw [e] at hM ⊢
    exact ⟨⟨hM, hT.plan, hT.tlm, hT.tls⟩, hQ⟩

omit [Host] in
/-- **The two tests of the dispatch's head**: fewer than two tasks, one thread or none. The second is the passes' own
(`head_tests`): the same code adds `TOPOLOGY`'s counts. -/
theorem tp_tests [Kraken.Labels] {E : Env} {n T perf eff : Nat} (hn : (E.vars 31).toNat = n)
    (t0 : E.load 5 0 8 = BitVec.ofNat 64 perf) (t8 : E.load 5 8 8 = BitVec.ofNat 64 eff) (hT : T = perf + eff)
    (hT60 : T < 2 ^ 60) :
    SBool.eval E (.cmp .ult .W64 (.var 31) (.lit 2)) = decide (n < 2) ∧
      SBool.eval E (.or (.cmp .ult .W64 topoN (.lit 1)) (.cmp .eq .W64 topoN (.lit 1))) = decide (T ≤ 1) := by
  refine ⟨?_, (head_tests rfl t0 t8 hT hT60).2⟩
  show CmpOp.apply .ult .W64 (E.vars 31) (BitVec.ofNat 64 2) = _
  rw [cmp_ult, hn, toNat_lit (show 2 < 2 ^ 64 by decide)]

/-- **The dispatch's head**: `IN_TASK` read `0` and set, `TOPOLOGY` read; the inline path (`c418`) or the pool's
(`c305`). -/
theorem Call.s291 (hp : Pre c) (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hit : c.ItOk it)
    (harg : ∀ q, InRange (off (rspOf c.m0) 8) 8 q → ¬ c.σ.own q ∧ ¬ scratchRet c.m0 c.S q) (hSc : Sc + 624 ≤ c.S)
    {st : MachineState} (hA : c.Lands k c291k (c.TpAt Sc it) st) :
    Eventually (step1 Host.exe) (fun s => c.Lands k c418 (c.InlT Sc it) s ∨ c.Lands k c305 (c.PoolT Sc it) s) st := by
  obtain ⟨g, hA⟩ := hA
  have hT := hA.p
  have hn : ((c291k.envAt k g st.data).vars 31).toNat = c.tpTasks := hT.tlm.tasks
  obtain ⟨perf, eff, hw0, hw8, -, hTpe, -⟩ := hp.topo
  have t0 : (c291k.envAt k g st.data).load 5 0 8 = BitVec.ofNat 64 perf :=
    Call.MemAt.topo_load hp hit harg hSc (A := c291k) rfl hA hT.mem (by decide)
      (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hw0)
  have t8 : (c291k.envAt k g st.data).load 5 8 8 = BitVec.ofNat 64 eff :=
    Call.MemAt.topo_load hp hit harg hSc (A := c291k) rfl hA hT.mem (by decide) hw8
  obtain ⟨hult, hone⟩ := tp_tests hn t0 t8 hTpe hp.T_lt
  refine At2.walk (cuts := [305, 418, 1497, 1609]) (jt := jt) hk hA w291 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- fewer than two tasks
    have h0 : c.tpTasks < 2 := of_decide_eq_true (hult.symm.trans hc.1)
    exact .done _ (Or.inl (Call.tpLeaf hp hit (A := c291k) (B := c418) rfl rfl rfl rfl hA hT hm hpc w291_0 w291_cov.1
      (Q := c.tpTasks < 2 ∨ c.T ≤ 1) (Or.inl h0)))
  · -- one thread
    have h0 : c.T ≤ 1 := of_decide_eq_true (hone.symm.trans hc.1)
    exact .done _ (Or.inl (Call.tpLeaf hp hit (A := c291k) (B := c418) rfl rfl rfl rfl hA hT hm hpc w291_1 w291_cov.1
      (Q := c.tpTasks < 2 ∨ c.T ≤ 1) (Or.inr h0)))
  · -- two tasks and two threads or more
    have h0 : ¬ c.T ≤ 1 := of_decide_eq_false (hone.symm.trans hc.1)
    have h1 : ¬ c.tpTasks < 2 := of_decide_eq_false (hult.symm.trans hc.2.1)
    exact .done _ (Or.inr (Call.tpLeaf hp hit (A := c291k) (B := c305) rfl rfl rfl rfl hA hT hm hpc w291_2 w291_cov.2
      (Q := 2 ≤ c.tpTasks ∧ 2 ≤ c.T) ⟨by omega, by omega⟩))

/-- **The inline path to its call** (424): there is a task, so the way out at 425 is not taken. -/
theorem Call.s418 (hp : Pre c) (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hit : c.ItOk it)
    {st : MachineState} (hA : c.Lands k c418 (c.InlT Sc it) st) :
    Eventually (step1 Host.exe) (c.Lands k c424 (c.InlT Sc it)) st := by
  obtain ⟨g, hA⟩ := hA
  obtain ⟨hT, hw⟩ := hA.p
  refine At2.walk (cuts := [424, 425]) (jt := jt) hk hA w418 ⟨trivial, trivial, trivial⟩
    ⟨fun s ⟨_, hc, _⟩ => ?_, fun s ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · -- 425: no task
    have h0 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 31) (g 31)) (BitVec.ofNat 64 0) = true := hc.1
    rw [ProverAsm.Commit.X64.Absorb.and_self_apply, cmp_eq] at h0
    have h1 : (g 31).toNat = 0 := (congrArg BitVec.toNat (of_decide_eq_true h0)).trans rfl
    have h2 : (g 31).toNat = c.tpTasks := hT.tlm.tasks
    have h3 := c.tpTasks_pos
    omega
  · exact .done _ (Call.tpLeaf hp hit (A := c418) (B := c424) rfl rfl rfl rfl hA hT hm hpc w418_1 w418_cov
      (Q := c.tpTasks < 2 ∨ c.T ≤ 1) hw)

/-- **From the transpose's `__tls_get_addr`'s return to its dispatch**: the inline call of the task closure (424), or
the pool's path (305), each before it runs, with the memory, the runtime and `IN_TASK` set. -/
theorem Call.to_transpose (hp : Pre c) (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hit : c.ItOk it)
    (harg : ∀ q, InRange (off (rspOf c.m0) 8) 8 q → ¬ c.σ.own q ∧ ¬ scratchRet c.m0 c.S q) (hSc : Sc + 624 ≤ c.S)
    {tb : BitVec 64} (he : it = tb + addrOf inTaskDtpoffLabel) {s0 s : MachineState}
    (hA : c.AfterTlsT k Sc tb s0 s) (hb : WordAt s.data.dmem it 1 0) :
    Eventually (step1 Host.exe)
      (fun s' => c.Lands k c424 (c.InlT Sc it) s' ∨ c.Lands k c305 (c.PoolT Sc it) s') s := by
  refine (Call.s291 hp hk hit harg hSc (Call.at291k hit he hA.1 hb)).bind fun s1 h1 => ?_
  rcases h1 with h1 | h1
  · exact (Call.s418 hp hk hit h1).mono fun _ h => .inl h
  · exact .done _ (.inr h1)

/-! ## What the edges have -/

omit [Host] in
/-- The arguments' registers at 424. -/
theorem c424_regs : c424.S.reg .rdi = some (.ptr 0 176) ∧ c424.S.reg .rsi = some (.lit 0) ∧
    c424.S.reg .rdx = some (.var 31) := by
  decide +kernel

/-- **At the inline call** (424): RDI the job's environment, RSI `0`, RDX the task count. -/
theorem Call.InlT.args {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c424 (c.InlT Sc it) g s (rtRel c.σ.own)) :
    reg s.data .rdi = c.fr 176 ∧ reg s.data .rsi = 0 ∧ (reg s.data .rdx).toNat = c.tpTasks := by
  have h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz := by rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have b0 : (c424.envAt k g s.data).base 0 = rspOf c.m0 - BitVec.ofNat 64 fsz :=
    (Env.base_eq (regions_at (A := c424) (r := 0) (j := 17) (n := fsz + 8) rfl)).trans h17
  obtain ⟨r1, r2, r3⟩ := c424_regs
  have hdi : reg s.data .rdi = (c424.envAt k g s.data).base 0 + BitVec.ofInt 64 176 := hA.m.regs .rdi _ r1
  have hsi : reg s.data .rsi = BitVec.ofNat 64 0 := hA.m.regs .rsi _ r2
  have hdx : reg s.data .rdx = g 31 := hA.m.regs .rdx _ r3
  refine ⟨?_, hsi, ?_⟩
  · rw [hdi, b0]
    rfl
  · rw [hdx]
    exact hA.p.1.tlm.tasks

/-- **At the inline call** (424): the `SCRATCH` cells off the GOT slots, the dispatcher's `WORKER_ID` word `0`, the
runtime at a state with the workers' scratches in place. -/
theorem Call.InlT.rt {B : Cut2} {g : Nat → BitVec 64} {s : MachineState} (hp : Pre c) (hSc : Sc + 624 ≤ c.S)
    (hsh : c.OffShared it) (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) B (c.InlT Sc it) g s (rtRel c.σ.own)) :
    CellsGot c.T c.sc.tbs c.sc.off ∧ WordAt s.data.dmem c.cell 8 0 ∧ ∃ σ', RtAt c.rt σ' s.data.dmem ∧
      SameThreads c.σ σ' ∧ σ'.live = c.σ.live ∧ (∀ p, σ'.own p → c.σ.own p ∨ Unm c.m0 p) ∧
      TlsScratch σ' c.T c.sc.tbs c.sc.off c.sc.lines s.data.dmem :=
  hA.p.1.mem.scratches hp hSc hsh fun _ h1 h2 => hA.kept.getRt h1 h2

/-- **On the pool's path** (305): the runtime at a state at which the pool is ready, so `POOL` holds the pool's address,
its `Once` word is `0`, and the pool is as between two dispatches (`PoolPre`), its lock free. -/
theorem Call.PoolT.pool {B : Cut2} {g : Nat → BitVec 64} {s : MachineState} (hp : Pre c) (hSc : Sc + 624 ≤ c.S)
    (hsh : c.OffShared it) (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) B (c.PoolT Sc it) g s (rtRel c.σ.own)) :
    WordAt s.data.dmem (addrOf poolLabel) 8 c.pool.toNat ∧ WordAt s.data.dmem (addrOf poolLabel + 8#64) 4 0 ∧
      ∃ σ', RtAt c.rt σ' s.data.dmem ∧ SameThreads c.σ σ' ∧ σ'.live = c.σ.live ∧
        (∀ p, σ'.own p → c.σ.own p ∨ Unm c.m0 p) ∧
        PoolReady σ' c.T c.pool c.wp c.cell c.sc s.data.dmem ∧
        PoolPre c.pool c.wp c.T (c.sc.tbs 0 + addrOf inTaskDtpoffLabel) c.cell σ' s.data.dmem :=
  hA.p.1.mem.pool hp hSc hsh (fun _ h1 h2 => hA.kept.getRt h1 h2) hA.p.2.2

end

end

#guard_axioms Call.at291k
#guard_axioms Call.s291
#guard_axioms Call.s418
#guard_axioms Call.to_transpose
#guard_axioms Call.InlT.args
#guard_axioms Call.InlT.rt
#guard_axioms Call.PoolT.pool

end ProverX64V3Clmul.Ntt.Transform
