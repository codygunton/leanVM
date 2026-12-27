module

public import ProverX64V3Clmul.Ntt.Transform.Plan3
public import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Ntt.Transform.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Transform
import ProverAsm.Heavy

/-!
# `transform`: from `.L…_75` (`c430`) to the gathered passes' call of `__tls_get_addr`

`Pre.s430`: from `c430`, the machine reaches directive 438, the call of `__tls_get_addr@PLT`, before it runs
(`Call.AtTls`): RDI is the address of `IN_TASK`'s `tls_index`, RSP is as in the body, and the facts at `c430` hold, so
the direction flag is clear and memory is the entry's but in the frame. The walk `w430` has 2 leaves: the jump to 820
(no gathered pass), refuted by `ReadsLanes` (`start < deep_start`), and the call. No stop is on the way.

**What the call still needs.** `TlsGetAddrSpec` asks of the state at the callee's entry `RtPre` for the stack below the
frame, a clear direction flag, and the 16 bytes of the `tls_index` at `addrOf inTaskTlsIndexLabel` mapped and not
wrapping around. `TransformPre` says neither of these bytes. After the call, the code reads the dispatcher's `IN_TASK`:
its address needs the `tls_index`'s offset word (at `8`) to be `0`, and a dispatch needs the byte mapped and `0`. These
facts are open; no theorem here assumes them.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

set_option Elab.async false

@[expose] public section

/-! ## The cut and the walk -/

/-- **The gathered passes' call of `__tls_get_addr@PLT`** (directive `438`), before it runs: RDI the address of
`IN_TASK`'s `tls_index`, RBP `log_d`, and the address of the source's words from `16` at `312(%rsp)`. -/
def c438 : Cut2 :=
  base 438 [(.rdi, .label inTaskTlsIndexLabel), (.rbx, .bin .sub .W64 (.var 21) (.var 2)), (.rbp, .var 21),
    (.r12, .var 2), (.r14, .lit 3)]
    (logW ++ storedW ++ [⟨0, 32, 8, .var 21⟩, ⟨0, 64, 8, .var 26⟩] ++ gW ++ [⟨0, 320, 8, .ptr 3 16⟩])

sym_walk w430 := run AdditiveNttF64Transform.code jt [438, 820] c430.i c430.S

theorem w430_1 : edgeOk2 [] c430 c438 7 w430.S1 limF = true := by
  decide +kernel

/-- Directive 438 is the call of `__tls_get_addr@PLT`. -/
theorem code_tls430 : AdditiveNttF64Transform.code[438]? =
    some (.instr (.regular .W64 .W64
      (.call (.rel (.sub (.label "__tls_get_addr@PLT") .after_current_instruction))))) := by
  decide +kernel

/-- RSP and RDI at the call. -/
theorem c438_regs : c438.S.reg .rsp = some (.ptr 0 8) ∧ c438.S.reg .rdi = some (.label inTaskTlsIndexLabel) := by
  decide +kernel

/-! ## The state at the call -/

section
variable [Host] {k : Nat} {c : Call}

/-- **The machine at the gathered passes' call of `__tls_get_addr@PLT`**, which it has not run: at directive 438 (`At2`)
with the facts at `c430`, RDI the address of `IN_TASK`'s `tls_index`, and RSP the frame's, `616` bytes below the
entry's. -/
def Call.AtTls (c : Call) (k : Nat) (g : Nat → BitVec 64) (s : MachineState) : Prop :=
  At2 k c.m0 fsz c.Out (fun _ _ => False) c438 c.P430 g s ∧ reg s.data .rdi = addrOf inTaskTlsIndexLabel ∧
    rspOf s.data = rspOf c.m0 - BitVec.ofNat 64 616

/-- At `c438` with the facts at `c430`, RDI and RSP are the call's. -/
theorem Call.atTls_of {g : Nat → BitVec 64} {s : MachineState}
    (hB : At2 k c.m0 fsz c.Out (fun _ _ => False) c438 c.P430 g s) : c.AtTls k g s := by
  refine ⟨hB, hB.m.regs .rdi _ c438_regs.2, ?_⟩
  have hr : rspOf s.data = (c438.envAt k g s.data).base 0 + BitVec.ofInt 64 8 := hB.m.regs .rsp _ c438_regs.1
  have hb : (c438.envAt k g s.data).base 0 = g 17 :=
    Env.base_eq (regions_at (A := c438) (r := 0) (j := 17) (n := fsz + 8) rfl)
  have h17 : g 17 + 624#64 = rspOf c.m0 := hB.fixed.base
  rw [hr, hb, ← h17]
  change g 17 + 8#64 = g 17 + 624#64 - 616#64
  bv_omega

/-- The facts at `c430` for the same ghosts, at a state that keeps the entry's memory. -/
theorem P430_of {g g' : Nat → BitVec 64} {d d' : MachineData} (h : c.P430 g d) (hd : d'.df = false) (hf : c.Fr0 d')
    (hg : ∀ j, g' j = g j) : c.P430 g' d' :=
  ⟨⟨P157_of h.1.1 hd hf fun j _ => hg j, by rw [hg 27]; exact h.1.2⟩, h.2⟩

/-! ## `c430` to the call -/

/-- **From `c430` to the call of `__tls_get_addr@PLT`** at directive 438, which has not run. The jump to 820 is refuted
(`ReadsLanes`), so no other end is on the way. The call itself needs facts that this theorem does not give (the module's
docstring): the `tls_index` at RDI mapped and not wrapping around, and, for its result, its offset word `0` and
`IN_TASK` mapped and `0`. -/
theorem Pre.s430 (hp : Pre c) (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c430 c.P430 g st) :
    Eventually (step1 Host.exe) (fun s => ∃ g', c.AtTls k g' s) st := by
  obtain ⟨_, _, -, -, -, hrcx, -⟩ := hp.args
  have e2 : ((c430.envAt k g st.data).vars 2).toNat = c.a.start :=
    (congrArg BitVec.toNat (hA.fixed.regs .rcx)).trans hrcx
  have e25 : ((c430.envAt k g st.data).vars 25).toNat =
      max (planParLog c.T c.a.N) (c.a.N - planDeep c.a.N c.a.numNtts c.a.start) := hA.p.1.1.2.2.1
  refine At2.walk (cuts := [438, 820]) (jt := jt) hk hA w430 ⟨trivial, trivial, trivial⟩
    ⟨fun _ ⟨_, hc, _⟩ => ?_, fun _ ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · -- 820, no gathered pass: `deep_start ≤ start`, which `ReadsLanes` excludes
    exfalso
    obtain ⟨h0, -⟩ := hc
    dsimp only at h0
    rw [le_eval, decide_eq_true_eq] at h0
    simp only [Sym.eval] at h0
    rw [e25, e2] at h0
    have hlt := hA.p.2.1
    rw [planDeepStart_eq] at hlt
    omega
  · -- the call
    have p140 := hA.p.1.1.1
    have hP : ∀ {d : MachineData}, d.df = false → c.Fr0 d → c.P430 (gOf [] (c430.envAt k g st.data)) d :=
      fun hd hf => P430_of hA.p hd hf fun _ => gOf_none rfl _
    exact .done _ ⟨_, Call.atTls_of (hp.edge (B := c438) (P' := c.P430) (σ := []) ⟨rfl, rfl, rfl, rfl⟩
      ⟨rfl, rfl, rfl, rfl⟩ hA p140.1.1.1 p140.1.1.2.1 hm hpc w430_1 rfl hP)⟩

end

end

#guard_axioms code_tls430
#guard_axioms Call.atTls_of
#guard_axioms Pre.s430

end ProverX64V3Clmul.Ntt.Transform
