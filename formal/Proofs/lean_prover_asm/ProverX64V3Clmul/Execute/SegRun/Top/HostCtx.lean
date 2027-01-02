module

public import ProverX64V3Clmul.Execute.ExecOnce.PoolEnv
public import ProverX64V3Clmul.Execute.SegRun.Top.CtxDef
public import ProverX64V3Clmul.Runtime.HostSame
public import ProverX64V3Clmul.Runtime.CutHost
public import ProverX64V3Clmul.Execute.ExecOnce.ExitUnmask
import ProverAsm.Heavy

/-!
# A call of `segments::run` at a host with the same labels and addresses (x86-64)

`Ctx` names the host, by the address of `TOPOLOGY` in the laws of its environment (`DispatchEnv`). **`Ctx.to`**: the same call at another host with the same labels; all its data is the same by definition. With it `host_same` takes each statement about a call from one host to the other.
-/

open NativeRustcX64

@[expose] public section

namespace ProverX64V3Clmul.Execute

/-- The environment at a host with the same labels. -/
def ExecOnce.DispatchEnv.to {K H : Host} (h : HostSame K H) (E : @ExecOnce.DispatchEnv H) : @ExecOnce.DispatchEnv K :=
  @ExecOnce.DispatchEnv.mk K E.Ok E.writes E.reads E.needs E.fresh_ok E.one_le E.keep E.reads_frame E.writes_frame E.fresh_ok_of E.needs_frame E.not_needs E.reads_own (by rw [h.labels]; exact E.topo) (by rw [h.labels]; exact E.topoReads)

/-- The environment that reads only `TOPOLOGY` is the same there. -/
theorem ExecOnce.topoEnv_to {K H : Host} (h : HostSame K H) {W : BitVec 64 → Prop} : (@ExecOnce.topoEnv H W).to h = @ExecOnce.topoEnv K W := by
  unfold ExecOnce.DispatchEnv.to ExecOnce.topoEnv
  simp only [ExecOnce.DispatchEnv.mk.injEq]
  exact ⟨by rw [h.labels], trivial, by rw [h.labels], trivial, trivial⟩

/-- The call at a host with the same labels. -/
def SegRun.Top.Ctx.to {K H : Host} (h : HostSame K H) (c : @SegRun.Top.Ctx H) : @SegRun.Top.Ctx K :=
  @SegRun.Top.Ctx.mk K c.K c.KSreads c.KSentries (c.E.to h) c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0 c.k

/-- The host with data at the directive `n` of `G` has the same labels and addresses, and the code `F`, which is not `G`, at the same places. -/
theorem _root_.HostSameAt.cut [H : Host] {F G : List Directive} {k n : Nat} (hF : ExecOnce.noData F = true) (hp : Placed G k) (hs : DispKit.siteOk G n = true) (ha : apart F G = true) : HostSameAt F (DispKit.cutHost H (k + n)) H :=
  { HostSame.mask H _ with code := funext fun _ ↦ propext ⟨ExecOnce.placed_unmask hF, DispKit.placed_cut hp hs ha⟩ }

end ProverX64V3Clmul.Execute
