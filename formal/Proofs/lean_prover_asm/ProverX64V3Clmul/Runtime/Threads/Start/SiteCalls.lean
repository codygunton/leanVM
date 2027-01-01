import ProverX64V3Clmul.Runtime.Threads.Start.Lift
import ProverX64V3Clmul.Runtime.Threads.Start.CallSites
import ProverX64V3Clmul.Runtime.Threads.Start.LibCall

/-!
# A library call site as a run within the rely (threads, a thread's start)

At a call site of the start the thread makes two moves: the call instruction (`Start/CallSites.lean`: it reads the
frame, and for `got_call` the GOT slot, and writes the return address into the frame) and the library's step at the
function's label (`Start/LibCall.lean`'s `stepAt_start`, `stepAt_free`, `stepAt_errno`, `stepAt_tls`, or
`Site.stepAt_mem`). `got_then` and `plt_then` chain them: from the site, a run of `StepAt` steps to the library step's
end `P`, where the library step is given at every state the call instruction can reach (`CallEnd`). The frame is in the
thread's stack; the GOT slot is kept (`Kp`, `StartImage`).
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
open ProverAsm.Threads.Lift (StepAt)

/-- **Where a call instruction leaves the thread** (from `u`, at directive `j` of a function placed at `k`, the frame
the `n` bytes at `b` with RSP `b + o`): at the callee's address `pc'`, the return address `j + 1`, RSP 8 lower, every
other register and the direction flag kept, no byte changed outside the frame, nor in it but the return address's 8,
and the frame still mapped. -/
def CallEnd [Host] (k j : Nat) (b : BitVec 64) (n o : Nat) (pc' : Int64) (u st : MachineState) : Prop :=
  st.pc = pc' ∧ retOf st.data = Host.addrOf (k + (j + 1)) ∧ rspOf st.data = rspOf u.data - 8#64 ∧
    (∀ r, r ≠ .rsp → reg st.data r = reg u.data r) ∧ st.data.df = u.data.df ∧
    SameOutside u.data.dmem st.data.dmem (InRange b n) ∧
    (∀ i < n, (i < o - 8 ∨ o ≤ i) → st.data.dmem.get? (b + BitVec.ofNat 64 i) = u.data.dmem.get? (b + BitVec.ofNat 64 i)) ∧
    Mapped st.data.dmem b n

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop} {tb : BitVec 64}
  {F : BitVec 64 → Prop} {R : DataMem → DataMem → Prop} {Lg : G → Prop}
  {L : PoolLayout} {i : Nat} {box tp dp p wp np : BitVec 64} {nl num : Nat}
  {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} {k j : Nat} {b : BitVec 64} {n o : Nat} {wl : List (BitVec 64)}

/-- **A call through the GOT, then the library's step**, as a run within `R`: the call instruction by `got_call`
(the frame in the thread's stack, none of `F`; the slot kept), then at each state it can reach the library's step
`hcall`, to `P`. -/
theorem got_then {l : Label} {S' : SState} (hlib : LibOffProg lib)
    {Kp : BitVec 64 → Prop} (hy : StartHyp Call Lg R tp Kp (StartWr L i box tp wp num))
    (hp : Placed code k) (hw : run code jt cuts j (cGot l n o) = some [⟨[], S', .call l (j + 1)⟩])
    (hc : CallLeaf S' o) (ho : 8 ≤ o) {u : MachineState} (hpc : u.pc = Host.addrOf (k + j))
    (hsp : rspOf u.data = b + BitVec.ofNat 64 o) (hf : Mapped u.data.dmem b n) (hnw : NoWrap b n)
    (hslot : WordAt u.data.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat)
    (hg : Mapped u.data.dmem (gotAddr l) 8) (hgn : NoWrap (gotAddr l) 8) (hap : Apart b n (gotAddr l) 8)
    (hst : ∀ q, InRange b n q → InRange (L.stack i).1 (L.stack i).2 q)
    (hD : ∀ q, InRange b n q → ¬ InRange (addrOf dtorsKeyLabel) 8 q)
    (hK : ∀ q, InRange (gotAddr l) 8 q → Kp q)
    (hwl : ∀ q, InRange b n q → q ∈ wl) (hF : ∀ q, F q → ¬ InRange b n q) {P : MachineState → Prop}
    (hcall : ∀ st, CallEnd k j b n o (Kraken.label! l) u st → StepAt lib Call Spawn tb F R Lg st P)
    (hi : j ∉ cuts := by decide)
    (hKi : KeptIn L i box tp dp p wp np nl num Kp := by exact KeptIn.b) :
    Eventually (StepAt lib Call Spawn tb F R Lg) P u :=
  eventually_trans _ _ _ _ (frameRo_stepAt hlib hy hst hK hD hwl hF
    (got_call hp hw hc ho hpc hsp hf hnw hslot hg hgn hap hi) hKi)
    fun st h ↦ .step st P (hcall st h) fun s' h' ↦ .done s' h'

/-- **A direct call, then the library's step**, as a run within `R` (`plt_call`, the frame in the thread's stack,
none of `F`). -/
theorem plt_then {l : Label} {S' : SState} (hlib : LibOffProg lib)
    {Kp : BitVec 64 → Prop} (hy : StartHyp Call Lg R tp Kp (StartWr L i box tp wp num))
    (hp : Placed code k) (hw : run code jt cuts j (cPlt n o) = some [⟨[], S', .call l (j + 1)⟩])
    (hc : CallLeaf S' o) (ho : 8 ≤ o) {u : MachineState} (hpc : u.pc = Host.addrOf (k + j))
    (hsp : rspOf u.data = b + BitVec.ofNat 64 o) (hf : Mapped u.data.dmem b n) (hnw : NoWrap b n)
    (hst : ∀ q, InRange b n q → InRange (L.stack i).1 (L.stack i).2 q)
    (hD : ∀ q, InRange b n q → ¬ InRange (addrOf dtorsKeyLabel) 8 q)
    (hwl : ∀ q, InRange b n q → q ∈ wl) (hF : ∀ q, F q → ¬ InRange b n q) {P : MachineState → Prop}
    (hcall : ∀ st, CallEnd k j b n o (Kraken.label! l) u st → StepAt lib Call Spawn tb F R Lg st P)
    (hi : j ∉ cuts := by decide)
    (hKi : KeptIn L i box tp dp p wp np nl num Kp := by exact KeptIn.b) :
    Eventually (StepAt lib Call Spawn tb F R Lg) P u :=
  eventually_trans _ _ _ _ (frame_stepAt hlib hy hst hD hwl hF (plt_call hp hw hc ho hpc hsp hf hnw hi) hKi)
    fun st h ↦ .step st P (hcall st h) fun s' h' ↦ .done s' h'

/-- **`got_then` reading atomically**: the call instruction reads the frame and the slot, kept bytes, within `Rd`. -/
theorem got_thenA {l : Label} {S' : SState} {W Rd : BitVec 64 → Prop}
    (hlib : LibOffProg lib)
    {Kp : BitVec 64 → Prop} (hy : StartHyp Call Lg R tp Kp (StartWr L i box tp wp num))
    (hp : Placed code k) (hw : run code jt cuts j (cGot l n o) = some [⟨[], S', .call l (j + 1)⟩])
    (hc : CallLeaf S' o) (ho : 8 ≤ o) {u : MachineState} (hpc : u.pc = Host.addrOf (k + j))
    (hsp : rspOf u.data = b + BitVec.ofNat 64 o) (hf : Mapped u.data.dmem b n) (hnw : NoWrap b n)
    (hslot : WordAt u.data.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat)
    (hg : Mapped u.data.dmem (gotAddr l) 8) (hgn : NoWrap (gotAddr l) 8) (hap : Apart b n (gotAddr l) 8)
    (hst : ∀ q, InRange b n q → InRange (L.stack i).1 (L.stack i).2 q)
    (hD : ∀ q, InRange b n q → ¬ InRange (addrOf dtorsKeyLabel) 8 q)
    (hK : ∀ q, InRange (gotAddr l) 8 q → Kp q)
    (hwl : ∀ q, InRange b n q → q ∈ wl) (hF : ∀ q, F q → ¬ InRange b n q)
    (hRd : ∀ q, InRange b n q ∨ InRange (gotAddr l) 8 q → Rd q) {P : MachineState → Prop}
    (hcall : ∀ st, CallEnd k j b n o (Kraken.label! l) u st → Lift.StepA lib Call Spawn tb F W Rd R Lg st P)
    (hi : j ∉ cuts := by decide)
    (hKi : KeptIn L i box tp dp p wp np nl num Kp := by exact KeptIn.b) :
    Eventually (Lift.StepA lib Call Spawn tb F W Rd R Lg) P u :=
  eventually_trans _ _ _ _ (Lift.eventually_rel (fun _ _ h ↦ ⟨h.1, h.2.mono (fun _ h ↦ h) hRd⟩)
    (frameRo_stepA (W' := W) hlib hy hst hK hD hwl hF (got_call hp hw hc ho hpc hsp hf hnw hslot hg hgn hap hi)
      hKi))
    fun st h ↦ .step st P (hcall st h) fun s' h' ↦ .done s' h'

/-- **`plt_then` reading atomically**: the call instruction reads the frame, within `Rd`. -/
theorem plt_thenA {l : Label} {S' : SState} {W Rd : BitVec 64 → Prop}
    (hlib : LibOffProg lib)
    {Kp : BitVec 64 → Prop} (hy : StartHyp Call Lg R tp Kp (StartWr L i box tp wp num))
    (hp : Placed code k) (hw : run code jt cuts j (cPlt n o) = some [⟨[], S', .call l (j + 1)⟩])
    (hc : CallLeaf S' o) (ho : 8 ≤ o) {u : MachineState} (hpc : u.pc = Host.addrOf (k + j))
    (hsp : rspOf u.data = b + BitVec.ofNat 64 o) (hf : Mapped u.data.dmem b n) (hnw : NoWrap b n)
    (hst : ∀ q, InRange b n q → InRange (L.stack i).1 (L.stack i).2 q)
    (hD : ∀ q, InRange b n q → ¬ InRange (addrOf dtorsKeyLabel) 8 q)
    (hwl : ∀ q, InRange b n q → q ∈ wl) (hF : ∀ q, F q → ¬ InRange b n q)
    (hRd : ∀ q, InRange b n q → Rd q) {P : MachineState → Prop}
    (hcall : ∀ st, CallEnd k j b n o (Kraken.label! l) u st → Lift.StepA lib Call Spawn tb F W Rd R Lg st P)
    (hi : j ∉ cuts := by decide)
    (hKi : KeptIn L i box tp dp p wp np nl num Kp := by exact KeptIn.b) :
    Eventually (Lift.StepA lib Call Spawn tb F W Rd R Lg) P u :=
  eventually_trans _ _ _ _ (Lift.eventually_rel (fun _ _ h ↦ ⟨h.1, h.2.mono (fun _ h ↦ h) hRd⟩)
    (eventually_stepA_start (W' := W) hlib hy (fun q hq ↦ hKi.stk q (hst q (hq.elim id id)))
      (fun q hq ↦ .inl (hst q hq)) (.apart hD) hwl hF (plt_call hp hw hc ho hpc hsp hf hnw hi)))
    fun st h ↦ .step st P (hcall st h) fun s' h' ↦ .done s' h'

end

end ProverAsm.Threads.Start
