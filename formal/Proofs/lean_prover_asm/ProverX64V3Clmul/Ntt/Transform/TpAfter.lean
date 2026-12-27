module

public import ProverX64V3Clmul.Ntt.Transform.TpStep
public import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Ntt.Transform.Cuts
public meta import ProverX64V3Clmul.Ntt.Transform.TpCuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Transform
import ProverAsm.Heavy

/-!
# `transform`: from the end of the transpose (425) to the gathered passes' call, or past them

Both paths of the transpose come to directive 425: the closure's return, and the pool's path after its join. The code
clears `IN_TASK`, sets the source's tag to `1` (the message is in the window), and tests whether a gathered pass is
left. Then it is at the passes' call of `__tls_get_addr@PLT` (438), before it runs, or past the passes (820).

| cut | directive | place |
| --- | --- | --- |
| `c425` | 425 | after the transpose, `IN_TASK` set, the source's tag still `3` |
| `c438t` | 438 | the passes' call: `c438` with the tag `1` and the `IN_TASK` byte's region, the byte `0` |
| `c820t` | 820 | no gathered pass |

`Call.s425` is this run. It asks nothing of the runtime, the output or the scratches: its facts (`Call.TiledAt`) are on
the plan's numbers and the addresses, and it says which bytes it writes. A caller carries the rest over these writes.

`TpReturn.lean` proves `c425` after the closure's return, and `TpPool.lean` after the pool's wait. **What is not here**:
the call at `c438t`, as `Call.tls_call` starts from `c438`.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

set_option Elab.async false

@[expose] public section

/-! ## The cuts and the walk -/

/-- The fields of a cut after the transpose, the source's tag `t`: `tpBase`'s, without the closure's words. -/
def teBase (t : Nat) (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) : Cut2 :=
  { tpBase i regs [] with
    words := [⟨3, 0, 8, .lit t⟩, ⟨5, 16, 4, .lit 0⟩] ++ savedW ++ argW ++ logW ++ storedW ++
      [⟨0, 32, 8, .var 21⟩, ⟨0, 64, 8, .var 26⟩] ++ gW ++ words }

/-- **After the transpose** (`.L…_74`, directive `425`): RBX `IN_TASK`'s address, RBP the plan's bound, R12 `start`. -/
def c425 : Cut2 := teBase 3 425 [(.rbx, itS), (.rbp, .var 25), (.r12, .var 2)] [⟨7, 0, 1, .lit 1⟩]

/-- **The gathered passes' call of `__tls_get_addr@PLT`** (directive `438`) after a transpose, before it runs. -/
def c438t : Cut2 :=
  { teBase 1 438 [(.rdi, .label inTaskTlsIndexLabel), (.rbx, itS), (.rbp, .var 21), (.r12, .var 2), (.r14, .lit 1)]
      [⟨7, 0, 1, .lit 0⟩, ⟨0, 320, 8, .ptr 3 16⟩] with ret := 439 }

/-- **Past the gathered passes** (`.L…_137`, directive `820`) after a transpose. -/
def c820t : Cut2 := teBase 1 820 [(.rbp, .var 21), (.r12, .var 2), (.r14, .lit 1)] [⟨7, 0, 1, .lit 0⟩]

sym_walk w425 := run AdditiveNttF64Transform.code jt [438, 820] c425.i c425.S

theorem w425_0 : edgeOk2 [] c425 c820t 8 w425.S0 dirtyG = true := by
  decide +kernel

theorem w425_1 : edgeOk2 [] c425 c438t 8 w425.S1 dirtyG = true := by
  decide +kernel

theorem w425_cov : (c425.dirty ++ dirtyG).all (covered [] [] c425 c820t) = true ∧
    (c425.dirty ++ dirtyG).all (covered [] [] c425 c438t) = true := by
  decide +kernel

/-! ## The run -/

section
variable [Kraken.Labels]

/-- **The facts at a cut after the transpose** that its code needs: the direction flag clear, the plan's numbers, the
stack argument's place, and `IN_TASK`'s address `it`, the thread's block and the byte's offset. -/
structure Call.TiledAt (c : Call) (it : BitVec 64) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  df : d.df = false
  plan : c.PlanT g
  addr : g 81 = it
  stk : g 17 + 632#64 = g 19
  tls : g 30 + addrOf inTaskDtpoffLabel = g 81

end

/-- **At cut `B`**, for some ghosts, in a run whose calls may have released the bytes `R`. -/
def Call.LandsR [Host] (c : Call) (k : Nat) (R : BitVec 64 → Prop) (B : Cut2)
    (P : (Nat → BitVec 64) → MachineData → Prop) (s : MachineState) : Prop :=
  ∃ g, At2 k c.m0 fsz c.Out (fun _ _ => False) B P g s (rtRel R)

section
variable [Host] {k : Nat} {c : Call} {it : BitVec 64}

/-- **A leaf after the transpose**, at `B`, the ghosts kept; the bytes that the walk wrote. -/
theorem Call.teLeaf {A B : Cut2} (hAr : A.rs = gaRs) (hBr : B.rs = gaRs) (hBa : B.aliases = tpA) (hBb : B.bounds = [])
    {P : (Nat → BitVec 64) → MachineData → Prop} {R : BitVec 64 → Prop} {g : Nat → BitVec 64} {st s : MachineState}
    {S : SState} (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) A P g st (rtRel R)) (hT : c.TiledAt it g st.data)
    (hm : Match (A.envAt k g st.data) S s.data) (hpc : s.pc = Host.addrOf (k + B.i))
    (hok : edgeOk2 [] A B 8 S dirtyG = true) (hcov : (A.dirty ++ dirtyG).all (covered [] [] A B) = true) :
    c.LandsR k R B (c.TiledAt it) s ∧ Kept st.data.dmem s.data.dmem ∧
      SameOutside st.data.dmem s.data.dmem (c.WD it) := by
  have e : gOf [] (A.envAt k g st.data) = g := funext fun _ => rfl
  have hw : writesWithin S dirtyG = true := by
    have := hok
    simp only [edgeOk2, Bool.and_eq_true] at this
    exact this.1.1.2
  have h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz := by rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have h8 : g 8 = reg c.m0 .r8 := hA.fixed.regs .r8
  have hT' : c.TiledAt it g s.data := ⟨hm.df.trans hT.df, hT.plan, hT.addr, hT.stk, hT.tls⟩
  refine ⟨⟨gOf [] (A.envAt k g st.data), hA.next hm hpc hok (fresh2_none (by rw [hBr]; decide)) ?_
    (fun q hq => by rw [hBb] at hq; cases hq)
    (fun a ha => covered_cov (ex := []) (H' := fun _ => False) (fun _ _ => rfl) hcov (fun _ h => h) a ha) ?_⟩,
    hm.kept_ro hA.wf, (hm.sameOutside_within hA.wf hw).mono fun a ha => Call.wd_of_lim (k := k) hAr h17 h8 hT.addr ha⟩
  · rw [e]
    exact tp_alias hBr hBa hT.stk hT.tls
  · rw [e]
    exact hT'

/-- **From the end of the transpose** (425): the gathered passes' call of `__tls_get_addr@PLT` (438), before it runs, if
the plan has a gathered pass; else directive 820. The code clears `IN_TASK`, sets the source's tag and writes the frame,
and nothing else. No stop is on the way. -/
theorem Call.s425 (hp : Pre c) (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k)
    {R : BitVec 64 → Prop} {st : MachineState} (hA : c.LandsR k R c425 (c.TiledAt it) st) :
    Eventually (step1 Host.exe) (fun s =>
      ((c.a.start < planDeepStart c.T c.a.N c.a.numNtts c.a.start ∧ c.LandsR k R c438t (c.TiledAt it) s) ∨
        (planDeepStart c.T c.a.N c.a.numNtts c.a.start ≤ c.a.start ∧ c.LandsR k R c820t (c.TiledAt it) s)) ∧
      Kept st.data.dmem s.data.dmem ∧ SameOutside st.data.dmem s.data.dmem (c.WD it)) st := by
  obtain ⟨g, hA⟩ := hA
  obtain ⟨_, _, -, -, -, hrcx, -⟩ := hp.args
  have e2 : ((c425.envAt k g st.data).vars 2).toNat = c.a.start :=
    (congrArg BitVec.toNat (hA.fixed.regs .rcx)).trans hrcx
  have e25 : ((c425.envAt k g st.data).vars 25).toNat =
      max (planParLog c.T c.a.N) (c.a.N - planDeep c.a.N c.a.numNtts c.a.start) := hA.p.plan.floor
  have hds := planDeepStart_eq c.T c.a.N c.a.numNtts c.a.start
  refine At2.walk (cuts := [438, 820]) (jt := jt) hk hA w425 ⟨trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => .done _ ?_, fun s ⟨hm, hc, hpc⟩ => .done _ ?_, trivial⟩
  · obtain ⟨h0, -⟩ := hc
    dsimp only at h0
    rw [le_eval, decide_eq_true_eq] at h0
    simp only [Sym.eval] at h0
    rw [e25, e2] at h0
    obtain ⟨h1, h2, h3⟩ := Call.teLeaf (A := c425) (B := c820t) rfl rfl rfl rfl hA hA.p hm hpc w425_0 w425_cov.1
    exact ⟨.inr ⟨by omega, h1⟩, h2, h3⟩
  · obtain ⟨h0, -⟩ := hc
    dsimp only at h0
    rw [le_eval, decide_eq_false_iff_not] at h0
    simp only [Sym.eval] at h0
    rw [e25, e2] at h0
    obtain ⟨h1, h2, h3⟩ := Call.teLeaf (A := c425) (B := c438t) rfl rfl rfl rfl hA hA.p hm hpc w425_1 w425_cov.2
    exact ⟨.inl ⟨by omega, h1⟩, h2, h3⟩

end

end

#guard_axioms Call.s425

end ProverX64V3Clmul.Ntt.Transform
