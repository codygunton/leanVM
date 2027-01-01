module

public import ProverX64V3Clmul.Ntt.Transform.PoOpen
public import ProverAsm.Runtime.QuietKit
public import ProverAsm.Runtime.ClaimIn
public import ProverAsm.Heavy

/-!
# A dispatch of `transform`: the wait after `drain`, and what the site shows of its call

The wait: `drain`'s return, the loop that closes `Pool::entry` (`lock cmpxchgq`), the spin on `Pool::exited`, and the
label after it, its `out`. The other workers may still run claims. The site holds the pool in a callee-saved register
and reads no slot of its frame. `PubSite.Ok.quiet` is the contract's `QuietWait`, from the check of the code
(`PubSite.Ok.wait`); `PubSite.Ok.at_out` the registers at `out`.

`DrainEntry.dispatchStop`: with the wait and the claims' stops, the site meets `DispatchAt`: all that the pool's contract
asks beside the job's own code. The claims' stops are in any set that the contract allows (`StopsOk`).
`DrainEntry.dispatchAt` is the case of any stop entry (`stopsOk_atStop`).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

set_option Elab.async false

public section

section
variable [Kraken.Labels]

/-- **The claims may reach any stop entry**: `resume_unwind` is one, so the site may raise a claim's panic again. -/
theorem stopsOk_atStop : StopsOk AtStop :=
  ⟨fun _ h => h, .inr fun _ h => ⟨resumeUnwindLabel, by decide +kernel, h⟩⟩

end

section
variable [Host] {k : Nat} {X : PubSite} {p : BitVec 64} {m : MachineData}

/-- **The site meets `QuietWait`**: its call entered at `m` with the pool in its register; `J` its states before the
call. -/
theorem PubSite.Ok.quiet (hX : X.Ok) (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k)
    {J : MachineState → Prop}
    (hJ : ∀ st, J st → st.pc = Kraken.label! drainLabel → rspOf st.data = rspOf m → reg st.data .rdi = p →
      ∀ g, calleeSaved g = true → st.data.regs.get64 g = m.regs.get64 g) (hK : (X.waitCtx p m).Ok) {c : Call}
    (hr : X.regs c (reg m)) (hret : retOf m = Host.addrOf (k + X.ret)) :
    QuietWait Host.exe p (X.waitCtx p m).Slot m J (Host.addrOf (k + X.ret + X.out))
      (Quiet.Inv (X.waitCtx p m) (k + X.ret) X.waitTable) :=
  Quiet.quietWait_of (K := X.waitCtx p m) (o := X.out) (kn := X.known) (Quiet.Frag.of_placed hk X.ret (X.out + 1)) hK
    hJ (hX.known c (reg m) hr) hret hX.wait

/-- **At `out`** the wait is over, and RSP and the registers `X.after` are as the call left them. -/
theorem PubSite.Ok.at_out (hX : X.Ok) (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) {st : MachineState}
    (h : Quiet.Inv (X.waitCtx p m) (k + X.ret) X.waitTable st) (hpc : st.pc = Host.addrOf (k + X.ret + X.out)) :
    rspOf st.data = rspOf m + 8#64 ∧ (∀ r ∈ X.after, st.data.regs.get64 r = m.regs.get64 r) ∧ st.data.df = false := by
  have hok := hX.after
  unfold PubSite.afterOk at hok
  have hall := List.all_eq_true.mp hok
  obtain ⟨x, hx, hxo, t, hs⟩ := Quiet.Inv.out (o := X.out) (Quiet.Frag.of_placed hk X.ret (X.out + 1)) h hpc
    (fun x hx => of_decide_eq_true (Bool.and_eq_true_iff.mp (hall x hx)).1) hX.last
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp (hall x hx)).2 with h | h
  · exact absurd hxo (of_decide_eq_true h)
  obtain ⟨h, ha⟩ := Bool.and_eq_true_iff.mp h
  have hsp := hs.regs _ (Quiet.getR_mem (of_decide_eq_true (Bool.and_eq_true_iff.mp h).2))
  refine ⟨?_, fun r hr => ?_, hs.df⟩
  · have h : st.data.regs.get64 .rsp = Quiet.Ctx.ini (X.waitCtx p m) .rsp + BitVec.ofNat 64 0 := hsp
    rw [BitVec.add_zero, Quiet.Ctx.ini, ite_eq_left rfl] at h
    exact h
  · obtain ⟨hne, hg⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ha r hr)
    have h : st.data.regs.get64 r = Quiet.Ctx.ini (X.waitCtx p m) r + BitVec.ofNat 64 0 :=
      hs.regs _ (Quiet.getR_mem (of_decide_eq_true hg))
    rw [BitVec.add_zero, Quiet.Ctx.ini, ite_eq_right (of_decide_eq_true hne)] at h
    exact h

end

/-! ## The site's part of the dispatch -/

section
variable [Host] {k : Nat} {X : PubSite} {c : Call} {it : BitVec 64} {ls : Nat → BitVec 64 × Nat} {σ : RtState}

/-- **What the site shows of its call of `drain`**: every premise of the pool's contract but the job's `Safe`, for
claims of `S` bytes of stack whose stops are in `stop`. -/
theorem DrainEntry.dispatchStop {stop : MachineState → Prop} (hstop : StopsOk stop) {m0 m : MachineData} {o : MachineState} {S : Nat}
    (E : DrainEntry X c it k S ls σ m0.dmem o m) (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hX : X.Ok)
    (hp : Pre c) (hs : c.PubShared it) (hv : c.VtOff it X.vtl) (hS : S + drainFrame + 624 ≤ c.S)
    (h : PoolSite X c it ls σ m0) :
    DispatchAt c.rt S c.T c.sc.tbs c.sc.off (X.job c) c.cell σ ls c.wp o m (X.waitCtx c.pool m).Slot
      (fun _ => False) (Host.addrOf (k + X.ret + X.out)) (c.poJ X k S σ.thr o.data)
      (Quiet.Inv (X.waitCtx c.pool m) (k + X.ret) X.waitTable) stop := by
  have hKS : ∀ q, ¬ (X.waitCtx c.pool m).Slot q := fun q ⟨_, ho, _⟩ => absurd ho List.not_mem_nil
  have hnw : c.pool.toNat + 640 ≤ 2 ^ 64 := (ProverX64V3Clmul.Runtime.PoolAt.bytes h.pool.pool).2
  have hne : X.pR ≠ .rsp := fun e => by
    have hc := hX.pool.1
    rw [e] at hc
    exact absurd hc (by unfold Open.callee; simp)
  have hK : (X.waitCtx c.pool m).Ok := ⟨E.pool, hne, by
      show c.pool.toNat + (poolExited + 8) ≤ 2 ^ 64
      unfold poolExited
      omega,
    fun _ ho => absurd ho List.not_mem_nil, fun _ ho => absurd ho List.not_mem_nil,
    fun _ ho => absurd ho List.not_mem_nil⟩
  have hSO : SiteOn c.m0 m c.S S c.pool (X.waitCtx c.pool m).Slot fun _ => False :=
    ⟨E.rdi, E.pre.1, fun q hq => (hp.callee_stk hS E.rsp hq).1,
      fun q hq => hq.elim (fun hq => absurd hq (hKS q)) False.elim⟩
  have hq : QuietWait Host.exe c.pool (X.waitCtx c.pool m).Slot m (c.poJ X k S σ.thr o.data)
      (Host.addrOf (k + X.ret + X.out)) (Quiet.Inv (X.waitCtx c.pool m) (k + X.ret) X.waitTable) :=
    hX.quiet hk E.saved hK E.regs E.ret
  exact {
    pre := E.pre
    cellEq := E.cellEq
    rtAt := E.rtAt
    tls := E.tls
    cells := E.cells
    loc := E.stk
    there := E.there
    room := E.room
    entry0 := E.entry0
    exited0 := E.exited0
    opened := ⟨_, E.opened _⟩
    quiet := by
      rw [E.rdi]
      exact hq
    stops := hstop
    slots := fun _ _ q hq => hq.elim (fun h => (hKS q h).elim) False.elim
    pool := fun _ _ => barFix_of_since (sc := c.sc) h.two (hp.entryAt hX.vt h.two hs hv) (E.mem.since h hX hp hs) hSO }

/-- **The same for claims that may reach any stop entry.** -/
theorem DrainEntry.dispatchAt {m0 m : MachineData} {o : MachineState} {S : Nat}
    (E : DrainEntry X c it k S ls σ m0.dmem o m) (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hX : X.Ok)
    (hp : Pre c) (hs : c.PubShared it) (hv : c.VtOff it X.vtl) (hS : S + drainFrame + 624 ≤ c.S)
    (h : PoolSite X c it ls σ m0) :
    DispatchAt c.rt S c.T c.sc.tbs c.sc.off (X.job c) c.cell σ ls c.wp o m (X.waitCtx c.pool m).Slot
      (fun _ => False) (Host.addrOf (k + X.ret + X.out)) (c.poJ X k S σ.thr o.data)
      (Quiet.Inv (X.waitCtx c.pool m) (k + X.ret) X.waitTable) AtStop :=
  E.dispatchStop stopsOk_atStop hk hX hp hs hv hS h

end

end

#guard_axioms PubSite.Ok.quiet
#guard_axioms PubSite.Ok.at_out
#guard_axioms DrainEntry.dispatchStop
#guard_axioms DrainEntry.dispatchAt

end ProverX64V3Clmul.Ntt.Transform
