module

public import ProverX64V3Clmul.Ntt.Transform.PoOpen
public import ProverAsm.Runtime.QuietKit
public import ProverAsm.Runtime.ClaimIn
public import ProverAsm.Heavy

/-!
# `transform`'s first dispatch: the wait after `drain`, and what the site shows of its call

The wait is directives 660 to 678: `drain`'s return, the loop that closes `Pool::entry` (`lock cmpxchgq`, 665), the
spin on `Pool::exited`, and the label after it, its `out`. The other workers may still run claims. The site holds the
pool in R14 and the closing bit in RBP, and reads no slot of its frame. `po_wait_check` is the check of the code,
`po_quiet` the contract's `QuietWait`, `po_out` the registers at `out`.

`DrainEntry.dispatchAt`: with the wait and the claims' stops, the site meets `DispatchAt`: all that the pool's contract
asks beside the job's own code. The claims may reach any stop entry (`stopsOk_atStop`): the scratch's allocation can
fail, and the site raises a claim's panic again.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

set_option Elab.async false

@[expose] public section

/-- The wait's directives. -/
def poWaitCode : List Directive := (AdditiveNttF64Transform.code.drop 660).take 19

/-- The registers of known value: RBP, the closing bit. -/
def poWaitKn : List (Reg64 × Nat) := [(.rbp, 2 ^ 63)]

/-- The checker's states of the wait. -/
def poWaitTable : List (Nat × Quiet.AS) := Quiet.table .r14 [] poWaitCode 18 (Quiet.start poWaitKn)

/-- What the code after the wait uses, as at the call. -/
def poWaitRegs : List (Reg64 × Quiet.AV) := [(.rsp, .ini .rsp 0), (.r14, .ini .r14 0), (.r12, .ini .r12 0)]

/-- The site: its call entered at `m`, for the pool at `p`. -/
abbrev poWaitCtx (p : BitVec 64) (m : MachineData) : Quiet.Ctx := ⟨p, m, .r14, []⟩

end

public section

theorem po_wait_check : Quiet.check .r14 [] poWaitCode 18 (Quiet.start poWaitKn) = true := by
  decide +kernel

/-- At `out` the wait is over, and those registers are as at the call. -/
theorem po_wait_regs : poWaitTable.all (fun x => decide (x.1 ≤ 18) && (decide (x.1 ≠ 18) ||
    (decide (x.2.ph = .waited) && poWaitRegs.all fun y => decide (Quiet.getR x.2.regs y.1 = some y.2)))) = true := by
  decide +kernel

theorem po_wait_last : Quiet.isInstr poWaitCode[18 - 1]? = true := by
  decide +kernel

section
variable [Kraken.Labels]

/-- **The claims may reach any stop entry**: `resume_unwind` is one, so the site may raise a claim's panic again. -/
theorem stopsOk_atStop : StopsOk AtStop :=
  ⟨fun _ h => h, .inr fun _ h => ⟨resumeUnwindLabel, by decide +kernel, h⟩⟩

end

section
variable [Host] {k : Nat} {p : BitVec 64} {m : MachineData}

/-- **The site meets `QuietWait`**: its call entered at `m` with the pool in R14 and the closing bit in RBP; `J` its
states before the call. -/
theorem po_quiet (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) {J : MachineState → Prop}
    (hJ : ∀ st, J st → st.pc = Kraken.label! drainLabel → rspOf st.data = rspOf m → reg st.data .rdi = p →
      ∀ g, calleeSaved g = true → st.data.regs.get64 g = m.regs.get64 g) (hK : (poWaitCtx p m).Ok)
    (hbp : m.regs.get64 .rbp = BitVec.ofNat 64 (2 ^ 63)) (hret : retOf m = Host.addrOf (k + 660)) :
    QuietWait Host.exe p (poWaitCtx p m).Slot m J (Host.addrOf (k + 678))
      (Quiet.Inv (poWaitCtx p m) (k + 660) poWaitTable) := by
  refine Quiet.quietWait_of (K := poWaitCtx p m) (o := 18) (kn := poWaitKn) (Quiet.Frag.of_placed hk 660 19) hK hJ
    (fun r n h => ?_) hret po_wait_check
  have e : poWaitKn.lookup r = if r = .rbp then some (2 ^ 63) else none := by cases r <;> rfl
  rw [e] at h
  split at h
  · rename_i hr
    cases h
    rw [hr]
    exact hbp
  · cases h

/-- **At `out`** the wait is over, and RSP, R14 and R12 are as the call left them. -/
theorem po_out (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) {st : MachineState}
    (h : Quiet.Inv (poWaitCtx p m) (k + 660) poWaitTable st) (hpc : st.pc = Host.addrOf (k + 678)) :
    rspOf st.data = rspOf m + 8#64 ∧ st.data.regs.get64 .r14 = m.regs.get64 .r14 ∧
      st.data.regs.get64 .r12 = m.regs.get64 .r12 ∧ st.data.df = false := by
  have hall := List.all_eq_true.mp po_wait_regs
  obtain ⟨x, hx, hxo, t, hs⟩ := Quiet.Inv.out (o := 18) (Quiet.Frag.of_placed hk 660 19) h hpc
    (fun x hx => of_decide_eq_true (Bool.and_eq_true_iff.mp (hall x hx)).1) po_wait_last
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp (hall x hx)).2 with h | h
  · exact absurd hxo (of_decide_eq_true h)
  have hr : ∀ y ∈ poWaitRegs, y ∈ x.2.regs := fun y hy =>
    Quiet.getR_mem (of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 y hy))
  have hreg := fun y hy => hs.regs y (hr y hy)
  have hini : ∀ {r : Reg64}, r ≠ .rsp →
      (Quiet.AV.ini r 0).Ok (poWaitCtx p m) t st.data.dmem (st.data.regs.get64 r) →
      st.data.regs.get64 r = m.regs.get64 r := by
    intro r hne h
    have h : st.data.regs.get64 r = Quiet.Ctx.ini (poWaitCtx p m) r + BitVec.ofNat 64 0 := h
    rw [h, BitVec.add_zero, Quiet.Ctx.ini, ite_eq_right hne]
  refine ⟨?_, hini nofun (hreg (.r14, .ini .r14 0) (by simp [poWaitRegs])),
    hini nofun (hreg (.r12, .ini .r12 0) (by simp [poWaitRegs])), hs.df⟩
  have h : st.data.regs.get64 .rsp = Quiet.Ctx.ini (poWaitCtx p m) .rsp + BitVec.ofNat 64 0 :=
    hreg (.rsp, .ini .rsp 0) (by simp [poWaitRegs])
  rw [BitVec.add_zero, Quiet.Ctx.ini, ite_eq_left rfl] at h
  exact h

end

/-! ## The site's part of the dispatch -/

section
variable [Host] {k : Nat} {c : Call} {it : BitVec 64} {σ : RtState}

/-- **What the site shows of its call of `drain`**: every premise of the pool's contract but the job's `Safe`, for
claims of `S` bytes of stack that may reach any stop entry. -/
theorem DrainEntry.dispatchAt (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hp : Pre c)
    (hs : c.PubShared it) {S : Nat} (hS : S + drainFrame + 624 ≤ c.S) {m0 m : MachineData} (h : PoolSite c it σ m0)
    {o : MachineState} (E : DrainEntry c k S σ m0.dmem o m) :
    DispatchAt c.rt S c.T c.sc.tbs c.sc.off c.passJob c.cell σ c.sc.lines c.wp o m (poWaitCtx c.pool m).Slot
      (fun _ => False) (Host.addrOf (k + 678)) (c.poJ k S σ.thr o.data)
      (Quiet.Inv (poWaitCtx c.pool m) (k + 660) poWaitTable) AtStop := by
  have hKS : ∀ q, ¬ (poWaitCtx c.pool m).Slot q := fun q ⟨_, ho, _⟩ => absurd ho List.not_mem_nil
  have hnw : c.pool.toNat + 640 ≤ 2 ^ 64 := (ProverX64V3Clmul.Runtime.PoolAt.bytes h.pool.pool).2
  have hK : (poWaitCtx c.pool m).Ok := ⟨E.r14, show Reg64.r14 ≠ .rsp from nofun, by
      show c.pool.toNat + (poolExited + 8) ≤ 2 ^ 64
      unfold poolExited
      omega,
    fun _ ho => absurd ho List.not_mem_nil, fun _ ho => absurd ho List.not_mem_nil,
    fun _ ho => absurd ho List.not_mem_nil⟩
  have hSO : SiteOn c.m0 m c.S S c.pool (poWaitCtx c.pool m).Slot fun _ => False :=
    ⟨E.rdi, E.pre.1, fun q hq => (hp.callee_stk hS E.rsp hq).1,
      fun q hq => hq.elim (fun hq => absurd hq (hKS q)) False.elim⟩
  have hq : QuietWait Host.exe c.pool (poWaitCtx c.pool m).Slot m (c.poJ k S σ.thr o.data) (Host.addrOf (k + 678))
      (Quiet.Inv (poWaitCtx c.pool m) (k + 660) poWaitTable) := po_quiet hk E.saved hK E.rbp E.ret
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
    pool := fun _ _ => barFix_of_since (sc := c.sc) h.two (hp.entryOk h.two hs) (E.mem.since h hp hs) hSO }

/-- **From the cut at 619 to the opening of the dispatch**, with the site's part of the pool's contract. -/
theorem Call.PoolAt.to_dispatchAt (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hp : Pre c) {Sc : Nat}
    (hSc : Sc + 624 ≤ c.S) (hsh : c.OffShared it) (hs : c.PubShared it) {S : Nat} (hS : S + drainFrame + 624 ≤ c.S)
    (hbud : c.rt.budget ≤ S) {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c619 (c.PoolAt Sc it) g s (rtRel c.σ.own)) :
    Eventually (step1 Host.exe) (fun o => o.pc = Host.addrOf (k + 648) ∧ ∃ σ d0 m,
      DrainEntry c k S σ d0 o m ∧
      DispatchAt c.rt S c.T c.sc.tbs c.sc.off c.passJob c.cell σ c.sc.lines c.wp o m (poWaitCtx c.pool m).Slot
        (fun _ => False) (Host.addrOf (k + 678)) (c.poJ k S σ.thr o.data)
        (Quiet.Inv (poWaitCtx c.pool m) (k + 660) poWaitTable) AtStop) s := by
  obtain ⟨σ, h⟩ := Call.PoolAt.site hp hSc hsh hs hA
  exact (pool_to_drain hk hp hs hS hbud hA.pc h).mono fun _ ⟨h1, h2⟩ =>
    ⟨h1, σ, _, _, h2, h2.dispatchAt hk hp hs hS h⟩

end

end

#guard_axioms po_quiet
#guard_axioms po_out
#guard_axioms DrainEntry.dispatchAt
#guard_axioms Call.PoolAt.to_dispatchAt

end ProverX64V3Clmul.Ntt.Transform
