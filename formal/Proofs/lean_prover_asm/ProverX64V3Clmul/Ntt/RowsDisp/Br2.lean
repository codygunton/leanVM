module

public import ProverX64V3Clmul.Ntt.RowsDisp.BrEnds
public import ProverX64V3Clmul.Ntt.RowsDisp.Sites
public import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Ntt.RowsDisp.Site
public meta import ProverX64V3Clmul.Ntt.RowsDisp.Join
public meta import ProverX64V3Clmul.Ntt.RowsDisp.Head
public meta import ProverX64V3Clmul.Ntt.RowsDisp.Ends
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Rows
import ProverAsm.Heavy

/-!
# `rows`' third dispatch (2024 to 2161), whole

`built_rows` for a codeword built again. `br2_dispatch` runs from the test of `IN_TASK`, whose address is in R14, to the
directive after it is cleared: on the pool with two parts and two threads or more, else in this thread. At the end
(`Br2At`) each part's rows are in the output, and the runtime, the pool and memory are as `Ended` says.

- `br2_flag`: from the head to the dispatch (2037) or to the inline path (2151).
- `br2_join`: from the end of the wait (2099) to the job's end (2159), the pool's locks released.

**Premises beside the job** (`Br2Pre`): the frame's words that hold R13, R15 and R14 (at `8(%rsp)`, `48(%rsp)` and
`56(%rsp)`), and `rows`' stack argument at `608(%rsp)`, which holds RBP's value.
-/

namespace ProverX64V3Clmul.Ntt.RowsDisp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.AdditiveNttF64Rows (code)
open ProverX64V3Clmul.Ntt.Transform (po_off cmp_ult Released joinGood joinBad)
open ProverX64V3Clmul.Runtime (wroteAt)
open ProverX64V3Clmul.Ntt.BuiltRows (BrArgs)

set_option Elab.async false

@[expose] public section

/-! ## The walks -/

/-- At the head: region `0` the frame, `1` `TOPOLOGY`'s 20 bytes (read-only), `2` the `IN_TASK` byte, its address in
R14. -/
def fg2S : SState :=
  initRo [1] [616, 20, 1] [(.rsp, .ptr 0 8), (.r14, .ptr 2 0)] [(topologyLabel, 1)] [] []

/-- **The leaves of `br2`'s walk**: to the pool with two tasks and two threads or more, else to the inline path;
`IN_TASK` is set. -/
def br2Good (lf : Leaf) : Bool :=
  ((decide (lf.stop = .at 2037) && decide ((oneBr1, false) ∈ lf.conds) && decide ((soloB, false) ∈ lf.conds)) ||
      (decide (lf.stop = .at 2151) && (decide ((oneBr1, true) ∈ lf.conds) || decide ((soloB, true) ∈ lf.conds)))) &&
    decide (lf.S.reg .rsp = some (.ptr 0 8)) && decide (lf.S.reg .r14 = some (.ptr 2 0)) &&
    [Reg64.rbx, .rbp, .r12, .r13, .r15].all (fun r => decide (lf.S.reg r = some (.reg r))) &&
    ProverX64V3Clmul.Trace.writesIn [2] lf.S && wroteAt 2 0 1 (.lit 1) lf.S.mem

sym_walk wFlagBr2 := run code jtD [2037, 2151, 2256, 2263] 2024 fg2S

/-- The cuts of the release: the job's end, the payload's path and the slow paths. -/
def br2JoinCuts : List Nat := [2147, 2159, 2318, 2325, 2331, 2342, 2356, 2370, 2380]

/-- The registers at the job's end. -/
def br2Rv : List (Reg64 × Sym) :=
  [(.rbx, .reg .rbx), (.rbp, .load 4 0 8), (.r13, .load 0 16 8), (.r14, .load 0 64 8), (.r15, .reg .r15)]

sym_walk wBr2Join := run code jtD br2JoinCuts 2099 (joinS .r14 (.load 0 48 8))

sym_walk wBr2Test := run code jtD [2154, 2159] 2151 tcS

sym_walk wBr2Call := run code jtD [] 2154 tcS

sym_walk wBr2Clear := run code jtD [2161] 2159 (ceS .r14)

/-! ## The whole -/

/-- **The registers and the frame's words that the code uses**, at 2024. -/
structure Br2Pre [Kraken.Labels] (c : Call) (d : MachineData) : Prop where
  task : reg d .r14 = c.it
  r13 : WordAt d.dmem (c.fr 16) 8 (reg d .r13).toNat
  r15 : WordAt d.dmem (c.fr 56) 8 (reg d .r15).toNat
  r14 : WordAt d.dmem (c.fr 64) 8 (reg d .r14).toNat
  rbp : WordAt d.dmem (c.fr 616) 8 (reg d .rbp).toNat

/-- **After the job** (2159) or after `IN_TASK` is cleared (2161), at directive `j`, `v` `IN_TASK`'s byte, from `d0` at
2024: the registers that the code keeps, and `Ended`. -/
structure Br2At [Host] (c : Call) (x : BrArgs) (k j : Nat) (v : UInt8) (d0 : MachineData) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + j)
  rsp : rspOf st.data = c.fbase + 8#64
  df : st.data.df = false
  r14 : reg st.data .r14 = c.it
  regs : ∀ r ∈ [Reg64.rbx, .rbp, .r13, .r15], reg st.data r = reg d0 r
  ended : Ended br2Site c x.Out x.All v st.data.dmem

end

public section

section
variable [Host] {k S kb ka kf kr N0 : Nat} {c : Call} {x : BrArgs} {O : BitVec 64 → Prop}

/-- **From `br2`'s head to its dispatch**, `it` `IN_TASK`'s byte, which is `0`, its address in R14: at 2037 with two
tasks and two threads or more, else at the inline path (2151). -/
theorem br2_flag (hk : NativeRustcX64.Placed code k) {B : BitVec 64} {st : MachineState} {it : BitVec 64}
    {T : Nat} (hwf : (fgEnv B it 0 st.data).WFRo) (hpc : st.pc = Host.addrOf (k + 2024))
    (hsp : rspOf st.data = B + 8#64) (h14 : reg st.data .r14 = it)
    (h0 : st.data.dmem.get? it = some 0) (ht : TopologyAt T st.data.dmem) (hT : T < 2 ^ 60) :
    Eventually (step1 Host.exe) (fun s => FlagAt B it [.rbx, .rbp, .r12, .r13, .r15] st.data s.data ∧
      reg s.data .r14 = it ∧
      ((s.pc = Host.addrOf (k + 2037) ∧ 2 ≤ (reg st.data .r12).toNat ∧ 2 ≤ T) ∨
        (s.pc = Host.addrOf (k + 2151) ∧ ((reg st.data .r12).toNat < 2 ∨ T = 1)))) st := by
  have hT0 : 1 ≤ T := by
    obtain ⟨_, _, -, -, -, rfl, h1⟩ := ht
    exact h1
  have hm0 : Match (fgEnv B it 0 st.data) fg2S st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
    · show reg st.data .rsp = B + BitVec.ofInt 64 8
      exact hsp
    · show reg st.data .r14 = it + BitVec.ofInt 64 0
      rw [h14, ProverX64V3Clmul.Trace.add_ofInt_zero]
  have eOne : oneBr1.eval (fgEnv B it 0 st.data) = decide ((reg st.data .r12).toNat < 2) := by
    show CmpOp.apply .ult .W64 (reg st.data .r12) (BitVec.ofNat 64 2) = _
    rw [cmp_ult]
    rfl
  refine (flag_run hk wFlagBr2 (good := br2Good) (by decide +kernel) hwf hpc hm0 h0 ht hT).mono fun s h' => ?_
  obtain ⟨lf, hg, hm, hpc', c1, c2⟩ := h'
  simp only [br2Good, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨⟨hst, g1⟩, g2⟩, g3⟩, g4⟩, g5⟩ := hg
  obtain ⟨m1, m2, m3⟩ := flag_mem hwf hm g4 g5
  refine ⟨⟨hm.regs .rsp _ g1, fun r hr => hm.regs r _ (of_decide_eq_true (List.all_eq_true.mp g3 r hr)), hm.df, m1, m2,
    m3⟩, (hm.regs .r14 _ g2).trans (ProverX64V3Clmul.Trace.add_ofInt_zero _), ?_⟩
  rcases hst with ⟨⟨h1, h2⟩, h3⟩ | ⟨h1, h2⟩
  · rw [h1] at hpc'
    exact .inl ⟨hpc', Nat.le_of_not_lt (of_decide_eq_false (eOne ▸ c1 _ _ h2)), by
      have := of_decide_eq_false (c2 _ h3)
      omega⟩
  · rw [h1] at hpc'
    exact .inr ⟨hpc', h2.imp (fun h2 => of_decide_eq_true (eOne ▸ c1 _ _ h2)) fun h2 => of_decide_eq_true (c2 _ h2)⟩

/-- **The release of the pool's locks after `br2`** (2099 to 2159). -/
theorem br2_join (hk : NativeRustcX64.Placed code k) (hp : Pre br2Site c) (hT : 2 ≤ c.T) (A : ArgOk c O)
    {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {s0 : MachineData} {st : MachineState}
    (h : Joined br2Site c k O Q s0 st) {v : BitVec 64} (hv : WordAt c.m0.dmem (c.fr 616) 8 v.toNat)
    {w y : BitVec 64} (h13 : WordAt s0.dmem (c.fr 16) 8 w.toNat) (h14 : WordAt s0.dmem (c.fr 64) 8 y.toNat) :
    Eventually (step1 Host.exe) (fun s => Released c.pool st.data.dmem s.data.dmem ∧
      s.pc = Host.addrOf (k + 2159) ∧ rspOf s.data = c.fbase + 8#64 ∧
      s.data.df = false ∧ reg s.data .rbx = reg s0 .rbx ∧ reg s.data .rbp = v ∧ reg s.data .r13 = w ∧
      reg s.data .r14 = y ∧ reg s.data .r15 = BitVec.ofNat 64 (wordOf s0.dmem (c.fr 56) 8)) st := by
  refine (join_run (rv := br2Rv) (stop := 2159) hk wBr2Join (by decide +kernel) (h.joEnv_wf hp hT A) h.pc h.rsp h.pool
    (jo_load h.lockw) h.waitEnd).mono fun s ⟨h1, h2, h3, h4, h5⟩ => ?_
  have hbx := h4 (.rbx, .reg .rbx) (by simp [br2Rv])
  have hbp := h4 (.rbp, .load 4 0 8) (by simp [br2Rv])
  have h13' := h4 (.r13, .load 0 16 8) (by simp [br2Rv])
  have h14' := h4 (.r14, .load 0 64 8) (by simp [br2Rv])
  have h15 := h4 (.r15, .reg .r15) (by simp [br2Rv])
  exact ⟨h5, h1, h2, h3.trans h.df, hbx.trans (h.regs .rbx (by simp [br2Site])), hbp.trans (h.arg_load hp A hv),
    h13'.trans (jo_load (h.word (by decide) h13)), h14'.trans (jo_load (h.word (by decide) h14)),
    h15.trans (h.slots (48, .r15) (by simp [br2Site]))⟩

/-- **`rows`' third dispatch**, from 2024 to 2161: `S` bytes of stack for a claim. -/
theorem br2_dispatch (hk : NativeRustcX64.Placed code k) (hp : Pre br2Site c) (hi : TaskOk c)
    (J : BrJob br2Site c x kb ka kf kr N0) (hO : OutOk c x.Out) (hr : OutRo c br2Site x.Out) (A : ArgOk c x.Out)
    (h0 : c.m0.dmem.get? c.it = some 0) (hn0 : 1 ≤ c.n) (hS : S + 1368 ≤ c.S) (hrt : c.rt.budget + 288 ≤ S)
    (hN0 : c.rt.budget + N0 + 208 ≤ S) (hlib : LoneLib c.rt (c.sc.tbs 0))
    (hd : DrainSpecMachine c.rt S c.cell c.sc.off) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 2024))
    (hm : st.data.dmem = c.m0.dmem) (hsp : rspOf st.data = c.fbase + 8#64) (hdf : st.data.df = false)
    (hn : (reg st.data .r12).toNat = c.n) (hw : Br2Pre c st.data) :
    Eventually (step1 Host.exe) (fun s => ClaimStop (ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls kf) s ∨ Br2At c x k 2161 0 st.data s) st := by
  have L0 : c.Rec x.Out c.σ c.sc.lines st.data.dmem := by
    rw [hm]
    exact Call.Rec.base hp
  have F : Fresh c x.Out c.σ c.sc.lines st.data st.data :=
    ⟨hsp, hdf, fun _ _ => rfl, L0, by rw [hm]; exact h0, fun _ _ _ => rfl⟩
  refine (br2_flag hk (L0.fgEnv_wf (tb := 0) hp hi hO) hpc hsp hw.task F.zero (L0.ready hp hi hO).1.1
    hp.T_lt).bind fun s1 ⟨T1, h14, hdst⟩ => ?_
  have h12 : (reg s1.data .r12).toNat = c.n := by
    rw [T1.regs .r12 (by simp)]
    exact hn
  have R : Armed br2Site c x.Out c.σ c.sc.lines s1.data := F.armed br2Site_ok hp hi hm T1.rsp T1.df h12 T1.kept
    (T1.mem.mono fun _ => .inr) T1.set
  have word : ∀ {o v : Nat}, 8 ≤ o ∧ o + 8 ≤ 616 ∧ (∀ w ∈ br2Site.wr, o + 8 ≤ w.1 ∨ w.1 + w.2 ≤ o) →
      WordAt st.data.dmem (c.fr o) 8 v → WordAt s1.data.dmem (c.fr o) 8 v := fun {o v} ho hw =>
    hw.of_agree fun i hlt => by
      rw [show c.fr o + BitVec.ofNat 64 i = c.fr (o + i) from po_off _ _ _, hm]
      exact R.frame _ (by omega) (by omega) ⟨fun w hw => by
        have := ho.2.2 w hw
        omega, fun _ hw => absurd hw List.not_mem_nil⟩
  have clear : ∀ s, Br2At c x k 2159 1 st.data s →
      Eventually (step1 Host.exe) (fun s => ClaimStop (ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls kf) s ∨ Br2At c x k 2161 0 st.data s) s := fun s h =>
    (clear_run hk (rs := [.rbx, .rbp, .r13, .r15]) wBr2Clear (by decide +kernel) hp hi hO all_stable h.pc h.rsp h.r14
      h.ended).mono fun _ ⟨b1, b2, b3, b4, b5, b6⟩ =>
        .inr ⟨b1, b2, b3.trans h.df, b4, fun r hr => (b5 r hr).trans (h.regs r hr), b6⟩
  rcases hdst with ⟨hpc1, -, hT⟩ | ⟨hpc1, -⟩
  · -- the pool
    have hv : WordAt c.m0.dmem (c.fr 616) 8 (reg st.data .rbp).toNat := by
      rw [← hm]
      exact hw.rbp
    refine (J.pool R hk br2Site_ok hp hi hO hr hT hS hrt hN0 hpc1 hd fun s2 h2 =>
      br2_join hk hp hT A h2 hv (word (by decide) hw.r13) (word (by decide) hw.r14)).bind fun s3 h3 => ?_
    rcases h3 with h3 | ⟨⟨b1, b2, b3, b4, b5, b6, b7, b8⟩, hE, -⟩
    · exact .done _ (.inl h3)
    refine clear s3 ⟨b1, b2, b3, b7.trans hw.task, fun r hr => ?_, hE⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact b4.trans (T1.regs .rbx (by simp))
    · exact b5
    · exact b6
    · rw [b8, (word (by decide) hw.r15).2]
      exact ProverX64V3Clmul.Trace.ofNat_toNat' _
  · -- this thread
    refine (inline_run hk (nR := .r12) (o := br2Site.env) wBr2Test (by decide +kernel) wBr2Call (by decide +kernel)
      (by simp [Open.callee]) (R.record.tcEnv_wf hp) hpc1 R.rsp (by omega)).bind
      fun s2 ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ => ?_
    refine (J.inline R br2Site_ok hp hi hO hr hS hrt hN0 hlib hn0 a1 a3 a4 a5 a6 a8 a9 a10).bind fun s3 h3 => ?_
    rcases h3 with h3 | ⟨⟨b1, b2, b3, b4⟩, hE, -⟩
    · exact .done _ (.inl h3)
    refine clear s3 ⟨b1.trans a2, b2, b3, (b4 .r14 rfl).trans ((a7 .r14 (by simp [Open.callee])).trans h14),
      fun r hr => ?_, hE⟩
    have h2 : calleeSaved r = true ∧ r ∈ Open.callee ∧ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> exact ⟨rfl, by simp [Open.callee], by simp⟩
    exact (b4 r h2.1).trans ((a7 r h2.2.1).trans (T1.regs r h2.2.2))

end

end

#guard_axioms br2_dispatch

end ProverX64V3Clmul.Ntt.RowsDisp
