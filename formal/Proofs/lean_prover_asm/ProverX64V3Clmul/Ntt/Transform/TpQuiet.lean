module

public import ProverX64V3Clmul.Ntt.Transform.TpOpen
public import ProverX64V3Clmul.Ntt.Transform.PoQuiet
public import ProverAsm.Runtime.QuietKit
public import ProverAsm.Runtime.ClaimIn
public import ProverAsm.Heavy

/-!
# `transform`'s transpose: the wait after `drain`, and what the site shows of its call

The wait is directives 347 to 366: `drain`'s return, the loop that closes `Pool::entry` (`lock cmpxchgq`, 353), the spin
on `Pool::exited`, and the label after it, its `out`. The other workers may still run claims. The site holds the pool in
RBX, loads the closing bit itself, and reads no slot of its frame. `tc_wait_check` is the check of the code, `tc_quiet`
the contract's `QuietWait`, `tc_out` the registers at `out`.

`TcEntry.dispatchAt`: with the wait and the claims' stops, the site meets `DispatchAt`: all that the pool's contract
asks beside the job's own code.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

set_option Elab.async false

@[expose] public section

/-- The wait's directives. -/
def tcWaitCode : List Directive := (AdditiveNttF64Transform.code.drop 347).take 20

/-- The checker's states of the wait. -/
def tcWaitTable : List (Nat × Quiet.AS) := Quiet.table .rbx [] tcWaitCode 19 (Quiet.start [])

/-- What the code after the wait uses, as at the call. -/
def tcWaitRegs : List (Reg64 × Quiet.AV) := [(.rsp, .ini .rsp 0), (.rbx, .ini .rbx 0)]

/-- The site: its call entered at `m`, for the pool at `p`. -/
abbrev tcWaitCtx (p : BitVec 64) (m : MachineData) : Quiet.Ctx := ⟨p, m, .rbx, []⟩

end

public section

theorem tc_wait_check : Quiet.check .rbx [] tcWaitCode 19 (Quiet.start []) = true := by
  decide +kernel

/-- At `out` the wait is over, and those registers are as at the call. -/
theorem tc_wait_regs : tcWaitTable.all (fun x => decide (x.1 ≤ 19) && (decide (x.1 ≠ 19) ||
    (decide (x.2.ph = .waited) && tcWaitRegs.all fun y => decide (Quiet.getR x.2.regs y.1 = some y.2)))) = true := by
  decide +kernel

theorem tc_wait_last : Quiet.isInstr tcWaitCode[19 - 1]? = true := by
  decide +kernel

section
variable [Host] {k : Nat} {p : BitVec 64} {m : MachineData}

/-- **The site meets `QuietWait`**: its call entered at `m` with the pool in RBX; `J` its states before the call. -/
theorem tc_quiet (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) {J : MachineState → Prop}
    (hJ : ∀ st, J st → st.pc = Kraken.label! drainLabel → rspOf st.data = rspOf m → reg st.data .rdi = p →
      ∀ g, calleeSaved g = true → st.data.regs.get64 g = m.regs.get64 g) (hK : (tcWaitCtx p m).Ok)
    (hret : retOf m = Host.addrOf (k + 347)) :
    QuietWait Host.exe p (tcWaitCtx p m).Slot m J (Host.addrOf (k + 366))
      (Quiet.Inv (tcWaitCtx p m) (k + 347) tcWaitTable) :=
  Quiet.quietWait_of (K := tcWaitCtx p m) (o := 19) (kn := []) (Quiet.Frag.of_placed hk 347 20) hK hJ
    (fun _ _ h => by cases h) hret tc_wait_check

/-- **At `out`** the wait is over, and RSP and RBX are as the call left them. -/
theorem tc_out (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) {st : MachineState}
    (h : Quiet.Inv (tcWaitCtx p m) (k + 347) tcWaitTable st) (hpc : st.pc = Host.addrOf (k + 366)) :
    rspOf st.data = rspOf m + 8#64 ∧ st.data.regs.get64 .rbx = m.regs.get64 .rbx ∧ st.data.df = false := by
  have hall := List.all_eq_true.mp tc_wait_regs
  obtain ⟨x, hx, hxo, t, hs⟩ := Quiet.Inv.out (o := 19) (Quiet.Frag.of_placed hk 347 20) h hpc
    (fun x hx => of_decide_eq_true (Bool.and_eq_true_iff.mp (hall x hx)).1) tc_wait_last
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp (hall x hx)).2 with h | h
  · exact absurd hxo (of_decide_eq_true h)
  have hreg := fun y hy => hs.regs y (Quiet.getR_mem (of_decide_eq_true
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 y hy)))
  refine ⟨?_, ?_, hs.df⟩
  · have h : st.data.regs.get64 .rsp = Quiet.Ctx.ini (tcWaitCtx p m) .rsp + BitVec.ofNat 64 0 :=
      hreg (.rsp, .ini .rsp 0) (by simp [tcWaitRegs])
    rw [BitVec.add_zero, Quiet.Ctx.ini, ite_eq_left rfl] at h
    exact h
  · have h : st.data.regs.get64 .rbx = Quiet.Ctx.ini (tcWaitCtx p m) .rbx + BitVec.ofNat 64 0 :=
      hreg (.rbx, .ini .rbx 0) (by simp [tcWaitRegs])
    rw [BitVec.add_zero, Quiet.Ctx.ini, ite_eq_right (show Reg64.rbx ≠ .rsp from nofun)] at h
    exact h

end

/-! ## The site's part of the dispatch -/

section
variable [Host] {k : Nat} {c : Call} {it : BitVec 64} {σ : RtState}

/-- **What the site shows of its call of `drain`**: every premise of the pool's contract but the job's `Safe`, for
claims of `S` bytes of stack that may reach any stop entry. -/
theorem TcEntry.dispatchAt (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hp : Pre c)
    (hs : c.PubShared it) (hv : c.TpShared it) {S : Nat} (hS : S + drainFrame + 624 ≤ c.S)
    {m0 m : MachineData} (h : TcSite c it σ m0) {o : MachineState} (E : TcEntry c it k S σ m0.dmem o m) :
    DispatchAt c.rt S c.T c.sc.tbs c.sc.off c.tlmJob c.cell σ c.sc.lines c.wp o m (tcWaitCtx c.pool m).Slot
      (fun _ => False) (Host.addrOf (k + 366)) (c.tcJ k S σ.thr o.data)
      (Quiet.Inv (tcWaitCtx c.pool m) (k + 347) tcWaitTable) AtStop := by
  have hKS : ∀ q, ¬ (tcWaitCtx c.pool m).Slot q := fun q ⟨_, ho, _⟩ => absurd ho List.not_mem_nil
  have hnw : c.pool.toNat + 640 ≤ 2 ^ 64 := (ProverX64V3Clmul.Runtime.PoolAt.bytes h.pool.pool).2
  have hK : (tcWaitCtx c.pool m).Ok := ⟨E.rbx, show Reg64.rbx ≠ .rsp from nofun, by
      show c.pool.toNat + (poolExited + 8) ≤ 2 ^ 64
      unfold poolExited
      omega,
    fun _ ho => absurd ho List.not_mem_nil, fun _ ho => absurd ho List.not_mem_nil,
    fun _ ho => absurd ho List.not_mem_nil⟩
  have hSO : SiteOn c.m0 m c.S S c.pool (tcWaitCtx c.pool m).Slot fun _ => False :=
    ⟨E.rdi, E.pre.1, fun q hq => (hp.callee_stk hS E.rsp hq).1,
      fun q hq => hq.elim (fun hq => absurd hq (hKS q)) False.elim⟩
  have hq : QuietWait Host.exe c.pool (tcWaitCtx c.pool m).Slot m (c.tcJ k S σ.thr o.data) (Host.addrOf (k + 366))
      (Quiet.Inv (tcWaitCtx c.pool m) (k + 347) tcWaitTable) := tc_quiet hk E.saved hK E.ret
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
    stops := stopsOk_atStop
    slots := fun _ _ q hq => hq.elim (fun h => (hKS q h).elim) False.elim
    pool := fun _ _ => barFix_of_since (sc := c.sc) h.two (hp.tlmEntryOk h.two hs hv) (E.mem.since h hp hs) hSO }

end

end

#guard_axioms tc_quiet
#guard_axioms tc_out
#guard_axioms TcEntry.dispatchAt

end ProverX64V3Clmul.Ntt.Transform
