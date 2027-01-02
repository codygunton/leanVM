module

public import ProverX64V3Clmul.Ntt.Transform.SkSite
import ProverAsm.Heavy

/-!
# `transform`'s `hand_over`, the pool's path: directive 1246

- `Call.HandSet`: what the code before 1246 leaves: the closure's words, the finished rows, the record of the runtime
  and memory (`Call.LateM`), and the words of the frame that the return reads. `Call.HandAt`: with the site.
- `Call.HandAt.sinkAt`, `Call.HandAt.tramp`, `Call.HandSet.endWords`: what the dispatch of the sink's claims
  (`SkSite.lean`) asks.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.TransformJobs

set_option Elab.async false

@[expose] public section

/-- **`hand_over`'s setup is over**, the runtime at `σ`, the workers' lines `ls`: the task count in R14, `IN_TASK`'s
address at `(%rsp)`, and the frame's words for the return, too. No layer is left for a deep pass (`over`), so the
window is the whole domain. -/
structure Call.HandSet [Host] (c : Call) (Ss : Nat) (it : BitVec 64) (ls : Nat → BitVec 64 × Nat)
    (σ : RtState) (m : MachineData) : Prop where
  rsp : rspOf m = c.fbase + 8#64
  df : m.df = false
  tasks : (reg m .r14).toNat = c.a.windowRows / 2 ^ c.a.blockLog c.T
  itw : WordAt m.dmem (c.fbase + BitVec.ofNat 64 8) 8 it.toNat
  flag : (reg m .rbp).toNat % 256 = 0
  win : c.HandWin Ss m.dmem
  late : c.LateM it σ ls m.dmem
  whole : c.a.windowRows = 2 ^ c.a.N
  ret : ∀ q, InRange (rspOf c.m0) 8 q → m.dmem.get? q = c.m0.dmem.get? q
  saved : ∀ y ∈ [(Reg64.rbx, 576), (.r12, 584), (.r13, 592), (.r14, 600), (.r15, 608), (.rbp, 616)],
    WordAt m.dmem (c.fr y.2) 8 (reg c.m0 y.1).toNat
  res : WordAt m.dmem (c.fr 528) 8 (reg c.m0 .rdi).toNat
  over : c.a.N ≤ c.ds
  plan : planFit (2 ^ 17) c.a.numNtts < 2 ^ 64 ∧
    ∀ y ∈ [(32, c.a.N), (72, c.a.numNtts), (136, c.a.start), (64, c.ds), (168, planFit (2 ^ 17) c.a.numNtts)],
      WordAt m.dmem (c.fr y.1) 8 y.2

/-- **At directive 1246**: the setup is over, and the pool is ready for the dispatch. -/
structure Call.HandAt [Host] (c : Call) (Ss : Nat) (it : BitVec 64) (ls : Nat → BitVec 64 × Nat) (σ : RtState)
    (m : MachineData) : Prop extends c.HandSet Ss it ls σ m where
  site : PoolSite handSite c it ls σ m

end

public section

section
variable [Host] {Stp StpS : MachineState → Prop} {k kh S Ss : Nat} {c : Call} {it : BitVec 64} {ls : Nat → BitVec 64 × Nat} {σ : RtState}
  {Bad : BitVec 64 → Prop} {s : MachineData}

omit [Host] in
/-- No pass was deferred. -/
theorem Call.HandSet.noDefer [Host] (h : c.HandSet Ss it ls σ s) : false = true ↔ c.ds < c.a.N :=
  ⟨fun e => absurd e Bool.false_ne_true, fun hlt => absurd h.over (Nat.not_le.mpr hlt)⟩

/-- The words of the frame for the return: no pass was deferred. -/
theorem Call.HandSet.endWords (h : c.HandSet Ss it ls σ s) : c.EndWords false s.dmem := by
  obtain ⟨g3, g4⟩ := h.plan
  exact ⟨fun hlt => absurd h.whole (Nat.ne_of_lt hlt), h.ret, h.saved, h.res, g3, h.noDefer, g4, h.win.rows⟩

/-- Directive 1246 is a site whose job calls the sink. -/
theorem Call.HandAt.sinkAt (h : c.HandAt Ss it ls σ s) : c.SinkAt handSite it ls σ s :=
  ⟨h.site, h.late, rfl, h.win.job⟩

/-- **The code of `hand_over`'s claims.** -/
theorem Call.HandAt.tramp (h : c.HandAt Ss it ls σ s)
    (hkh : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.TwiddlesAdditiveNttF64Closure0.code kh) (hp : Pre c)
    (hP : TransformPreOnceTo StpS Bad Host.exe c.rt c.S Ss c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.J c.H c.m0)
    (hBad : ∀ q, Bad q → InHole q) (hs : c.PubShared it) (hv : c.VtOff it handOverVtableLabel) (hin : c.InlShared it)
    (hso : c.SinkOff it) (hS : S + drainFrame + 624 ≤ c.S) (hSs : Ss + 32 ≤ S) (hC : c.j.Composes c.J c.H)
    (hfr : ∀ q, InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q → ¬ c.j.Fresh q) :
    c.TrampAt Stp handSite it k S Ss ls σ s.dmem Bad := by
  refine ⟨_, .none, ?_⟩
  intro m o E stk mem D En hB Pl Loc P e1 e2 e3 e4 e5 e6 e7 e8 J r hlen hwords Q steps l0 short stop _
  exact ⟨_, @ProverX64V3Clmul.Ntt.HandOver.hoTrampOk (Host.because short) _ _ _ _ _ _ _ (J.because short stop) _ _ _ _ ((E.hoAt h.site hp hs hv hin hso hP.2.2.2.2.2.2.1 hS h.win hkh hfr
    hSs (by rw [e3, e4, e5]; exact hC) hBad (fun q hq => (hP.1 q hq).1)
    (SinkStart.of_pre (by rw [e3, e4, e5]; exact hP)) e1 e2 e3 e4 e5 e6 e7 e8 En hB Pl).because short stop) (r.because short stop) hlen hwords⟩

end

end

#guard_axioms Call.HandAt.tramp

end ProverX64V3Clmul.Ntt.Transform
