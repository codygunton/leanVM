module

public import Bridge.ProverAsm.Statement.Runtime.Pool
public import ProverAsm.Runtime.GapRun
public import ProverAsm.Heavy
public import ProverX64V3Clmul.KeccakGkr.Frame
public import Elf.X64.Sym
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Div
public meta import Elf.X64.Sym.Div
public import Bridge.ProverX64V3Clmul.Code.Pool.ParallelDrain
public meta import Bridge.ProverX64V3Clmul.Code.Pool.ParallelDrain

/-!
# Check: the old `DrainPre` lets `drain` call through its own frame (untrusted)

`DrainPreOld` is `DrainPre` as it was on `b-hrk-held` (2066b4b94b). It states the job's `call` slot
(`JobAt`'s `VtableSlotAt`) but not where it lies. The pinned `drain` pushes RBP first and loads the slot
(directive 54, `movq 40(%r13), %r13`) after its pushes and its `lock xaddq` on the pool's counter, and
calls through it (directive 56). With the vtable at `rsp − 48`, the slot is the 8 bytes `pushq %rbp`
writes, so the first claim calls RBP.

`drain_not_returns` is a CONDITIONAL NEGATIVE TEST: from a state with the job and the pool as `Setup`
says (one task, the counter `0`, `num_threads()` `1`, the vtable `rsp − 48`), RBP `a` where no
directive starts, the return address starting no directive, and stops (`Stp`) only at addresses where no
directive starts and not at `a`, the run never returns and never stops. `old_pre`: the state meets
`DrainPreOld`; `drain_blocked`: the fix's `DrainApart` excludes it. That it refutes `DrainSpecRaceFree`
needs a job meeting that contract's other hypotheses (the trivial job of `f1-inventory.md` §5.2): not
built here.

The repeated claims: the slot is read once; later claims call through R13, which each claim keeps
(`ClaimPost`'s `Saved`), as it keeps RBX (the pool), R14 (the data), R15 (the task count) and R12. The
counter is read again after each claim (directives 57 and 94).
-/

namespace ProverAsm.Runtime.DrainGap

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Pool ProverAsm.Runtime.Gap

@[expose] public section

/-- `DrainPre` at 2066b4b94b. -/
def DrainPreOld [Kraken.Labels] (S T : Nat) (job : Job) (cell : BitVec 64) (c w0 : Nat) (m : MachineData) :
    Prop :=
  let p := reg m .rdi
  StackOk m (S + drainFrame) ∧ (rspOf m).toNat % 16 = 8 ∧ TopologyAt T m.dmem ∧ NoWrap p poolBytes ∧
    WordAt m.dmem (p + BitVec.ofNat 64 poolCounter) 8 c ∧ JobAt p job m.dmem ∧
    WordAt m.dmem cell 8 w0 ∧ w0 < T ∧ m.df = false

/-- **The state's facts**: the stack, the pool at RDI and `TOPOLOGY` mapped and apart; the counter `0`,
the job's data `1`, its vtable `rsp − 48`, one task; `TOPOLOGY` one worker, initialized. -/
structure Setup [Kraken.Labels] (m : MachineData) : Prop where
  stk : StackOk m 80
  pm : Mapped m.dmem (reg m .rdi) 640
  pn : NoWrap (reg m .rdi) 640
  tm : Mapped m.dmem (addrOf topologyLabel) 20
  tn : NoWrap (addrOf topologyLabel) 20
  a01 : Apart (rspOf m - 80#64) 88 (reg m .rdi) 640
  a02 : Apart (rspOf m - 80#64) 88 (addrOf topologyLabel) 20
  a12 : Apart (reg m .rdi) 640 (addrOf topologyLabel) 20
  ctr : WordAt m.dmem (reg m .rdi + BitVec.ofNat 64 128) 8 0
  dat : WordAt m.dmem (reg m .rdi + BitVec.ofNat 64 512) 8 1
  vt : WordAt m.dmem (reg m .rdi + BitVec.ofNat 64 520) 8 (rspOf m - 48#64).toNat
  tsk : WordAt m.dmem (reg m .rdi + BitVec.ofNat 64 528) 8 1
  perf : WordAt m.dmem (addrOf topologyLabel + BitVec.ofNat 64 0) 8 1
  eff : WordAt m.dmem (addrOf topologyLabel + BitVec.ofNat 64 8) 8 0
  word : WordAt m.dmem (addrOf topologyLabel + BitVec.ofNat 64 16) 4 0

def sDbase : SState :=
  { init [88, 640, 20] [(.rsp, .ptr 0 80), (.rdi, .ptr 1 0)] [(topologyLabel, 2)] with roRegions := [2] }

def sD : SState :=
  ((((((sDbase.withKnownBytes 1 128 8 (.lit 0)).withKnownBytes 1 512 8 (.lit 1)).withKnownBytes 1 520 8
    (.ptr 0 32)).withKnownBytes 1 528 8 (.lit 1)).withKnownBytes 2 0 8 (.lit 1)).withKnownBytes 2 8 8
    (.lit 0)).withKnownBytes 2 16 4 (.lit 0)

/-- The walks' environment: region 0 the 80 bytes below RSP and the return address, 1 the pool, 2
`TOPOLOGY` (read only); variables 40 and 41 the division's quotient `0` and remainder `1`. -/
abbrev envD [Kraken.Labels] (m : MachineData) (ret : BitVec 64) : Env :=
  { Env.ofMachine m [(rspOf m - 80#64, 88), (reg m .rdi, 640), (addrOf topologyLabel, 20)]
      (fun n ↦ if n = 40 then 0#64 else if n = 41 then 1#64 else 0#64) ret with roRegions := [2] }

end

set_option Elab.async false

sym_walk dW := run ParallelDrain.code ParallelDrain.jumpTargets [39] 0 sD
sym_walk dW2 := run ParallelDrain.code ParallelDrain.jumpTargets [] 40 (afterDiv 40 41 dW.S0)

public section

/-- **To the division** (`divl %r12d`, directive 39), which the executor does not follow. -/
theorem d_eq : run ParallelDrain.code ParallelDrain.jumpTargets [39] 0 sD = some [⟨[], dW.S0, .at 39⟩] := dW

/-- **From the division**: the counter's `lock xaddq`, the load of the `call` slot, and the call
through it, the slot holding the pushed RBP. -/
theorem d2_eq : run ParallelDrain.code ParallelDrain.jumpTargets [] 40 (afterDiv 40 41 dW.S0) =
    some [⟨[], dW2.S0, .callAt (.reg .rbp) 57⟩] := dW2

theorem d_regs : dW.S0.reg .rax = some (.lit 1) ∧ dW.S0.reg .rdx = some (.lit 0) ∧
    dW.S0.reg .r12 = some (.lit 4) := by decide

theorem d2_rsp : dW2.S0.reg .rsp = some (.ptr 0 0) := by decide

theorem entry_zero : ParallelDrain.entryOffset = 0 := by decide +kernel

theorem div_at : [divDir .W32 .r12].IsInfixAt ParallelDrain.code 39 :=
  List.isInfixAt_iff_getElem?.mpr fun i hi ↦ by
    have : i = 0 := by simp at hi; omega
    subst this
    show ParallelDrain.code[39 + 0]? = some (divDir .W32 .r12)
    decide +kernel

/-- A known word's bytes, for `withKnownBytes`. -/
theorem kb [Kraken.Labels] {env : Env} {r o n v : Nat} {b : BitVec 64} {d : DataMem} (hd : env.mem0 = d)
    (hb : env.base r = b) (h : WordAt d (b + BitVec.ofNat 64 o) n v) (hv : (BitVec.ofNat 64 v).toNat = v)
    {i : Nat} (hi : i < n) :
    env.mem0.get? (env.base r + BitVec.ofNat 64 (o + i)) = some (byteOf ((Sym.lit v).eval env) i) := by
  rw [hd, hb, ← addr_add, h.byte hi]
  show _ = some (UInt8.ofNat ((BitVec.ofNat 64 v).toNat / 2 ^ (8 * i)))
  rw [hv, Nat.pow_mul]

end

section Run

variable [Host] {k : Nat} {m : MachineData}

/-- **The run reaches RBP's value**, with RSP 80 below the entry's. -/
theorem drain_reach (hp : Placed ParallelDrain.code k) (h : Setup m) :
    Eventually (step1 Host.exe)
      (fun t ↦ t.pc = Int64.ofBitVec (reg m .rbp) ∧ rspOf t.data = rspOf m - 80#64)
      ⟨m, Kraken.label! drainLabel⟩ := by
  let E := envD m (Host.addrOf (k + 57)).toBitVec
  have hR : 80 ≤ (rspOf m).toNat := h.stk.1
  have htop := h.stk.2.1
  have e80 : (rspOf m - 80#64).toNat = (rspOf m).toNat - 80 := ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le hR
  have hsn : NoWrap (rspOf m - 80#64) 88 := by unfold NoWrap; rw [e80]; omega
  have hwf : E.WFRo := by
    refine Env.wf_of_ro ⟨⟨fun i hi ↦ h.stk.2.2 i hi, hsn⟩, ⟨h.pm, h.pn⟩, ⟨h.tm, h.tn⟩, trivial⟩ ?_
    intro r r' b b' n n' hro hne hb hb'
    match r, r', hb, hb' with
    | 0, 0, _, _ => exact absurd rfl hne
    | 0, 1, hb, hb' => cases hb; cases hb'; exact h.a01
    | 0, 2, hb, hb' => cases hb; cases hb'; exact h.a02
    | 1, 0, hb, hb' => cases hb; cases hb'; exact Or.symm h.a01
    | 1, 1, _, _ => exact absurd rfl hne
    | 1, 2, hb, hb' => cases hb; cases hb'; exact h.a12
    | 0, _ + 3, _, hb' => nomatch hb'
    | 1, _ + 3, _, hb' => nomatch hb'
    | 2, _, _, _ => exact (hro (show 2 ∈ [2] by decide)).elim
    | _ + 3, _, hb, _ => nomatch hb
  have hm0 : Match E sDbase m := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
    · show rspOf m = (rspOf m - 80#64) + BitVec.ofInt 64 80
      rw [show BitVec.ofInt 64 80 = 80#64 by decide, BitVec.sub_add_cancel]
    · show reg m .rdi = reg m .rdi + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
  have hvt : ∀ i < 8, E.mem0.get? (E.base 1 + BitVec.ofNat 64 (520 + i)) =
      some (byteOf ((Sym.ptr 0 32).eval E) i) := fun i hi ↦ by
    rw [show (Sym.ptr 0 32).eval E = rspOf m - 48#64 by
      show (rspOf m - 80#64) + BitVec.ofInt 64 32 = _
      rw [show BitVec.ofInt 64 32 = 32#64 by decide]; bv_omega]
    show m.dmem.get? (reg m .rdi + BitVec.ofNat 64 (520 + i)) = _
    rw [← addr_add, h.vt.byte hi]
    show _ = some (UInt8.ofNat ((rspOf m - 48#64).toNat / 2 ^ (8 * i)))
    rw [Nat.pow_mul]
  have hm : Match E sD m :=
    ((((((hm0.withKnownBytes fun i hi ↦ kb rfl rfl h.ctr rfl hi).withKnownBytes
      fun i hi ↦ kb rfl rfl h.dat rfl hi).withKnownBytes hvt).withKnownBytes
      fun i hi ↦ kb rfl rfl h.tsk rfl hi).withKnownBytes fun i hi ↦ kb rfl rfl h.perf rfl hi).withKnownBytes
      fun i hi ↦ kb rfl rfl h.eff rfl hi).withKnownBytes fun i hi ↦ kb rfl rfl h.word rfl hi
  rw [show drainLabel = ParallelDrain.entryLabel from rfl, hp.label ParallelDrain.entry_at, entry_zero]
  refine walk_cases (st := ⟨m, Host.addrOf (k + 0)⟩) hp d_eq hwf
    (fun lf hlf ↦ by rw [List.mem_singleton] at hlf; subst hlf; trivial) rfl hm fun lf hlf st1 h1 ↦ ?_
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm1, -, hpc1⟩ := h1
  obtain ⟨d1, pc1⟩ := st1
  simp only at hpc1 hm1
  subst hpc1
  obtain ⟨hrax, hrdx, hr12⟩ := d_regs
  have vrax : d1.regs.get64 .rax = 1#64 := hm1.regs .rax _ hrax
  have vrdx : d1.regs.get64 .rdx = 0#64 := hm1.regs .rdx _ hrdx
  have vr12 : d1.regs.get64 .r12 = 4#64 := hm1.regs .r12 _ hr12
  refine Eventually.bind (step_div (Or.inl rfl) (r := .r12) (i := 40) (j := 41)
    (div_at.trans_of hp.1 (by decide) rfl) hm1 (by rw [vrdx]; decide) (by rw [vr12]; decide)
    (by rw [vrax, vr12]; rfl) (by rw [vrax, vr12]; rfl)) fun st2 ⟨hpc2, hm2⟩ ↦ ?_
  obtain ⟨d2, pc2⟩ := st2
  simp only at hpc2 hm2
  subst hpc2
  refine walk_cases (st := ⟨d2, Host.addrOf (k + 39 + 1)⟩) hp d2_eq hwf
    (fun lf hlf ↦ by rw [List.mem_singleton] at hlf; subst hlf; rfl) rfl hm2 fun lf hlf st3 h3 ↦ ?_
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm3, -, hpc3, -⟩ := h3
  refine .done _ ⟨hpc3, ?_⟩
  rw [show rspOf st3.data = _ from hm3.regs .rsp _ d2_rsp]
  show (rspOf m - 80#64) + BitVec.ofInt 64 0 = _
  rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]

/-- **The call through the slot does not return**: from the state, with RBP `a` where no directive
starts, the return address starting no directive, and `Stp` only at addresses where no directive
starts and not at `a`, neither `drain`'s return nor a stop is inevitable. -/
theorem drain_not_returns (hp : Placed ParallelDrain.code k) (h : Setup m)
    (hna : Host.exe.directivesAtAddress (Int64.ofBitVec (reg m .rbp)) = [])
    (hret : Host.exe.directivesAtAddress (retOf m) = [])
    {Stp : MachineState → Prop} (hstp : ∀ st, Stp st → Host.exe.directivesAtAddress st.pc = [] ∧
      st.pc ≠ Int64.ofBitVec (reg m .rbp)) {X : MachineState → Prop} :
    ¬ Eventually (step1 Host.exe)
      (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ X st) ∨ Stp st)
      ⟨m, Kraken.label! drainLabel⟩ := by
  intro hP
  have hQ := drain_reach hp h
  have hne : rspOf m + 8#64 ≠ rspOf m - 80#64 := by bv_omega
  refine never (eventually_weaken _ _ (fun _ ↦ False) _ (fun t ht ↦ ?_) (meet hP hQ))
  rcases ht with ⟨hx, hq'⟩ | ⟨⟨h1, h2⟩, hp'⟩
  · rcases hx with ⟨h1, h2, -⟩ | hs
    · have hq := eventually_stuck (by rw [h1]; exact hret) hq'
      exact hne (h2.symm.trans hq.2)
    · have hq := eventually_stuck (hstp t hs).1 hq'
      exact (hstp t hs).2 hq.1
  · rcases eventually_stuck (by rw [h1]; exact hna) hp' with ⟨-, h2', -⟩ | hs
    · exact hne (h2'.symm.trans h2)
    · exact (hstp t hs).2 h1

end Run

section Pre

variable [Kraken.Labels] {m : MachineData}

/-- **The state meets the old precondition**, with `S + drainFrame` bytes of stack, RSP `8` modulo
`16`, the slot `rsp − 8` holding the trampoline `e` (as `JobAt` asks), the thread's `WORKER_ID` `0`
and the direction flag clear. -/
theorem old_pre (h : Setup m) {S : Nat} {cell : BitVec 64} {e : Int64} (hstk : StackOk m (S + drainFrame))
    (h16 : (rspOf m).toNat % 16 = 8) (hslot : WordAt m.dmem (rspOf m - 8#64) 8 e.toBitVec.toNat)
    (hcell : WordAt m.dmem cell 8 0) (hdf : m.df = false) :
    DrainPreOld S 1 ⟨1#64, rspOf m - 48#64, 1, e⟩ cell 0 0 m := by
  have hR : 80 ≤ (rspOf m).toNat := h.stk.1
  refine ⟨hstk, h16, ⟨1, 0, ?_, ?_, ?_, rfl, by decide, by decide⟩, h.pn, h.ctr,
    ⟨(by show (1#64 : BitVec 64) ≠ 0; decide), h.dat, h.vt, h.tsk, ?_, ?_⟩, hcell, by decide, hdf⟩
  · have := h.perf; rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  · exact h.eff
  · exact h.word
  · show WordAt m.dmem (rspOf m - 48#64 + BitVec.ofNat 64 40) 8 e.toBitVec.toNat
    rw [show rspOf m - 48#64 + BitVec.ofNat 64 40 = rspOf m - 8#64 by
      rw [show BitVec.ofNat 64 40 = 40#64 from rfl]; bv_omega]
    exact hslot
  · show (rspOf m - 48#64).toNat + (40 + 8) ≤ 2 ^ 64
    rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by omega)]
    have := h.stk.2.1
    omega

omit [Kraken.Labels] in
/-- **The fix excludes the state**: the slot `rsp − 8` is on `drain`'s stack. -/
theorem drain_blocked {S : Nat} {e : Int64} (hstk : StackOk m (S + drainFrame)) :
    ¬ DrainApart S ⟨1#64, rspOf m - 48#64, 1, e⟩ m := by
  have hR := hstk.1
  have htop := hstk.2.1
  rintro ⟨-, hs⟩
  have e8 : (rspOf m - 8#64).toNat = (rspOf m).toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by unfold drainFrame at hR; omega)
  refine (hs (rspOf m - 8#64) ?_).1 ?_
  · show InRange (rspOf m - 48#64 + BitVec.ofNat 64 40) 8 (rspOf m - 8#64)
    rw [show rspOf m - 48#64 + BitVec.ofNat 64 40 = rspOf m - 8#64 by
      rw [show BitVec.ofNat 64 40 = 40#64 from rfl]; bv_omega]
    unfold InRange; rw [BitVec.sub_self]; decide
  · rw [ProverX64V3Clmul.KeccakGkr.scratchRet_iff hR htop, e8]
    have hdf : drainFrame = 128 := rfl
    omega

end Pre

#guard_axioms drain_reach
#guard_axioms drain_not_returns
#guard_axioms old_pre
#guard_axioms drain_blocked

end ProverAsm.Runtime.DrainGap
