module

public import ProverX64V3Clmul.Runtime.MetAt
public import ProverX64V3Clmul.Runtime.SetupNarrow
import ProverX64V3Clmul.Runtime.DispKit.InitInvDef
import ProverAsm.Heavy

/-!
# A stop inside a call, with the call in the same execution (x86-64)

A callee's contract says: from its entry each run returns, or it is at an end in `E`. A walk that takes the contract with a set of ends keeps only the end. So its end on an execution `t` does not say that `t` made the call. Here the set of ends is
made from the execution, and says it. No walk changes.

- `Entered t e P p g`: at its place `p` the execution is at the callee's entry `e`, with the precondition `P g`;
- `NoReturn t Q E p g n`: from `p` it comes to `n`, in `E`, and no place from `p` on is a return of this call;
- **`OwnEnd t e P Q F E q`**: the state `q` is an end of a call that `t` makes. `own`: `q` is the entry of a call of `t` that never returns and comes to its end `F` (the usual `F` is `NoReturn`). `other`: `q` is in `E`, and a possible run reaches it inside the call, from the entry of a
  call of `t` that did return in `t`: on the way to `q` the call has not returned;
- **`callOrStop_own`**: the callee's contract with the ends `OwnEnd`, or a state that `t` does not have (`OrOff`). `t`'s own return is a return there, so a walk goes on after it;
- `TopoOwn`, `PoolOwn`: the two setups; **`setupsEnd_own`**: they have these ends by their trusted contracts.

**What `other` leaves open.** There `t` is at a state in `E`, and it made the call, but this call returned. Another way of the machine comes to the same state, equal in all registers and memory, before the call returns on this way. That `t` is at this state in the call is not said. A state that `t` comes to after the call's return is no end by that alone.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- **At the place `p` the execution `t` is at the callee's entry `e`**, with the precondition for the ghost `g`. -/
def Entered {γ : Type _} (t : Nat → MachineState) (e : Int64) (P : γ → MachineData → Prop) (p : Nat) (g : γ) : Prop := (t p).pc = e ∧ P g (t p).data

/-- **The call at `p` comes to an end at `n`** (`E`, for the state `t p` at which `t` entered the call), and `t` never returns from it** with its postcondition. -/
def NoReturn {γ : Type _} (t : Nat → MachineState) (Q : γ → MachineData → MachineData → Prop) (E : MachineState → MachineState → Prop) (p : Nat) (g : γ) (n : Nat) : Prop :=
  E (t p) (t n) ∧ ∀ j, p ≤ j → ¬ Returned (Q g) (t p).data (t j)

/-- **`q` is an end of a call that `t` makes.** `F p g n`: what is said of the end `n` of the call at `p`. -/
inductive OwnEnd [Host] {γ : Type _} (t : Nat → MachineState) (e : Int64) (P : γ → MachineData → Prop) (Q : γ → MachineData → MachineData → Prop) (F : Nat → γ → Nat → Prop) (E : MachineState → MachineState → Prop)
    (q : MachineState) : Prop
  /-- `q` is the entry of a call of `t`, `t` never returns from this call, and it comes from there to an end of it. -/
  | own {p : Nat} {g : γ} {n : Nat} (at_ : t p = q) (entered : Entered t e P p g) (stays : ∀ j, p ≤ j → ¬ Returned (Q g) (t p).data (t j)) (le : p ≤ n) (end_ : F p g n)
  /-- `q` is an end for the state at which `t` entered the call, and a possible run reaches it from the entry of a call of `t`, with no return of the call on the way; in `t` itself this call returned, at `n`. -/
  | other {p : Nat} {g : γ} {n : Nat} (stop : E (t p) q) (entered : Entered t e P p g) (le : p ≤ n) (back : Returned (Q g) (t p).data (t n)) (runs : RunsBy Host.exe (Returned (Q g) (t p).data) (t p) q)

/-- **`E`, or a state that is at no place of `t`.** -/
def OrOff (E : MachineState → Prop) (t : Nat → MachineState) (q : MachineState) : Prop := E q ∨ ∀ i, t i ≠ q

/-- **An end of a call of `TOPOLOGY`'s setup that `t` makes.** The ghosts: the stack, at least the library's, and the runtime's state. -/
def TopoOwn [Host] (t : Nat → MachineState) (rt : Runtime) (tb : BitVec 64) : MachineState → Prop :=
  let P := fun (g : { S : Nat // rt.budget ≤ S } × RtState) ↦ TopoInitPre rt g.1.1 (fun σ m ↦ TopoSetupIn g.1.1 σ tb m) g.2
  let Q := fun (g : { S : Nat // rt.budget ≤ S } × RtState) m m' ↦ (∃ σ' T, TopoInitPost rt g.1.1 (InStatics (topoStatics tb)) g.2 m m' σ' T) ∧ m'.df = false
  OwnEnd t (Kraken.label! topologyInitLabel) P Q (NoReturn t Q fun _ ↦ TopologyInitEnd AtStop) fun _ ↦ TopologyInitEnd AtStop

/-- **An end of a call of `POOL`'s setup that `t` makes**, one of the six of `PoolInitEnd` for the state at which `t` entered the setup. The ghosts: the stack, at least the library's, the runtime's state and the number of threads. -/
def PoolOwn [Host] (t : Nat → MachineState) (rt : Runtime) (tb : BitVec 64) (off : Nat) : MachineState → Prop :=
  let P := fun (g : { S : Nat // rt.budget ≤ S } × RtState × Nat) ↦ PoolInitPre rt g.1.1 g.2.1 g.2.2 tb off
  let Q := fun (g : { S : Nat // rt.budget ≤ S } × RtState × Nat) m m' ↦ (∃ σ' p wp, PoolInitPost rt g.1.1 off g.2.1 g.2.2 m m' σ' p wp) ∧ m'.df = false
  OwnEnd t (Kraken.label! poolInitLabel) P Q (NoReturn t Q PoolInitEnd) PoolInitEnd

end

public section

variable [Host] {γ : Type _} {t : Nat → MachineState} {e : Int64} {P : γ → MachineData → Prop} {Q : γ → MachineData → MachineData → Prop} {F : Nat → γ → Nat → Prop} {E : MachineState → MachineState → Prop} {E1 : MachineState → Prop}

omit [Host] in
theorem OrOff.on {i : Nat} (h : OrOff E1 t (t i)) : E1 (t i) := h.resolve_right fun h ↦ h i rfl

/-- **A callee's contract with the ends that `t` itself has.** `hF`: a call of `t` that does not return comes to `F`. -/
theorem callOrStop_own (h : ∀ g, CallOrEnd E e (P g) (Q g))
    (hF : ∀ p g, Entered t e P p g → (∀ n, p ≤ n → ¬ Returned (Q g) (t p).data (t n)) → ∃ n, p ≤ n ∧ F p g n) (g : γ) : CallOrStop (OrOff (OwnEnd t e P Q F E) t) e (P g) (Q g) := fun m hm ↦ by
  by_cases hon : ∃ p, t p = ⟨m, e⟩
  swap
  · exact .done _ (.inr (.inr fun i hi ↦ hon ⟨i, hi⟩))
  obtain ⟨p, hp⟩ := hon
  have hent : Entered t e P p g := by rw [Entered, hp]; exact ⟨rfl, hm⟩
  by_cases hret : ∃ n, p ≤ n ∧ Returned (Q g) (t p).data (t n)
  · -- `t` returns from the call: the other ways of the machine return, or come to a state of `t`, or to one that `t` does not have
    obtain ⟨n, h1, h2⟩ := hret
    refine (eventually_runsBy (R := Returned (Q g) m) (fun _ h ↦ .inl h) (h g m hm)).mono fun st ⟨hs, hr⟩ ↦ hs.imp_right fun hE ↦ ?_
    by_cases hq : ∃ i, t i = st
    · exact .inl (.other (by rw [hp]; exact hE) hent h1 h2 (by rw [hp]; exact hr))
    · exact .inr fun i hi ↦ hq ⟨i, hi⟩
  · -- it does not: the entry is the end
    have stays : ∀ n, p ≤ n → ¬ Returned (Q g) (t p).data (t n) := fun n h1 h2 ↦ hret ⟨n, h1, h2⟩
    obtain ⟨n, h1, h2⟩ := hF p g hent stays
    exact .done _ (.inr (.inl (.own hp hent stays h1 h2)))

/-- **The usual end**: `t` comes from the entry to `E`, and does not return. -/
theorem noReturn_of (ht : Trace t) (hbase : (t 0).data.fsBase = Host.tp) (h : ∀ g, CallOrEnd E e (P g) (Q g)) {p : Nat} {g : γ} (hent : Entered t e P p g) (hret : ∀ n, p ≤ n → ¬ Returned (Q g) (t p).data (t n)) :
    ∃ n, p ≤ n ∧ NoReturn t Q E p g n := by
  obtain ⟨n, h1, h2⟩ := (h g _ hent.2).along_trace ht hbase (i := p) (by rw [← hent.1])
  have hp : t p = ⟨(t p).data, e⟩ := by rw [← hent.1]
  exact ⟨n, h1, hp ▸ h2.resolve_left (hret n h1), hret⟩

/-- **`TOPOLOGY`'s contract with the flag gives the slow path's contract**, for a premise `Rd` that gives what it asks
(`TopoSetupIn`) and bytes `G` that hold the statics it writes besides `TOPOLOGY`. -/
theorem TopoInitIn.of_df {rt : Runtime} {S : Nat} {tb : BitVec 64} (h : Topo.TopologyInitDfIn (TopologyInitEnd AtStop) rt S tb)
    {Rd : RtState → MachineData → Prop} {G : BitVec 64 → Prop} (hRd : ∀ σ m, Rd σ m → TopoSetupIn S σ tb m)
    (hG : ∀ q, InStatics (topoStatics tb) q → G q) :
    TopoInitIn (TopologyInitEnd AtStop) rt S Rd G := fun σ m ⟨h1, h2, h3, h4, h5, hdf, hal, hR⟩ ↦ by
  have hI := hRd σ m hR
  have hw : ∀ q, (InRange (addrOf topologyLabel) 24 q ∨ InStatics (topoStatics (σ.tls 0)) q) →
      InRange (addrOf topologyLabel) topoSize q ∨ G q := fun q hq ↦ hq.imp_right fun hq ↦ hG q (hI.tls0 ▸ hq)
  refine (h σ m ⟨h1, hI.tls0, h2, h3, fun p hp ↦ ⟨h4 p hp, hI.off p hp⟩, h5, hI.once, hI.statics,
    hI.kept, hI.std, hI.vtable, hI.random, hI.image, hI.errno, hI.errnoTopo, hdf, hal⟩).mono fun _ h' ↦ h'.imp ?_ id
  rintro ⟨hpc, hsp, σ', T, ⟨hsv, hinv, hla, hso, hown, hgot⟩, p1, p2, p3, p4, p5, p6, p7, p8, hd⟩
  exact ⟨hpc, hsp, ⟨σ', T, ⟨hsv, hinv, hla, fun q hq ↦ hso q fun hx ↦ hq (hx.imp_right fun hx ↦
      hx.imp_right fun hx ↦ hx.imp_left (hw q)),
    fun q hq ↦ (hown q hq).imp_right fun hx ↦ hx.imp_right (hw q), hgot⟩, p1, p2, p3, p4, p5, p6, p7, p8⟩, hd⟩

/-- **The two setups end only in calls that `t` makes**, or off `t`, by their contracts with the flag (`hdk`) at each stack of at least the library's. -/
theorem setupsEnd_own {rt : Runtime} {tb : BitVec 64} {off : Nat} (ht : Trace t) (hbase : (t 0).data.fsBase = Host.tp) (hdk : LibDf rt rt.budget tb off) :
    SetupsEnd (OrOff (TopoOwn t rt tb) t) (OrOff (PoolOwn t rt tb off) t) rt tb off where
  topo {S Rd} hS hRd _ _ := by
    have h : ∀ g : { S : Nat // rt.budget ≤ S } × RtState, CallOrEnd (fun _ ↦ TopologyInitEnd AtStop) (Kraken.label! topologyInitLabel) (TopoInitPre rt g.1.1 (fun σ m ↦ TopoSetupIn g.1.1 σ tb m) g.2)
        (fun m m' ↦ (∃ σ' T, TopoInitPost rt g.1.1 (InStatics (topoStatics tb)) g.2 m m' σ' T) ∧ m'.df = false) := fun g ↦ TopoInitIn.of_df (hdk.topology.up g.1.2) (fun _ _ h ↦ h) (fun _ h ↦ h) g.2
    exact fun σ m hm ↦ callOrStop_own h (fun p g h1 h2 ↦ noReturn_of ht hbase h h1 h2) (⟨S, hS⟩, σ) m
      ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1, hRd σ m hm⟩
  pool {S} hS _ _ := by
    have h : ∀ g : { S : Nat // rt.budget ≤ S } × RtState × Nat, CallOrEnd PoolInitEnd (Kraken.label! poolInitLabel) (PoolInitPre rt g.1.1 g.2.1 g.2.2 tb off)
        (fun m m' ↦ (∃ σ' p wp, PoolInitPost rt g.1.1 off g.2.1 g.2.2 m m' σ' p wp) ∧ m'.df = false) := fun g ↦ (hdk.pool.up g.1.2) g.2.1 g.2.2
    exact fun σ T ↦ callOrStop_own h (fun p g h1 h2 ↦ noReturn_of ht hbase h h1 h2) (⟨S, hS⟩, σ, T)

/-- **The places are after `k`**, for an own end at the state `t k`: `t` is at the entry of the call at a place `p ≥ k`, and does not return from there. -/
theorem OwnEnd.from (ht : Trace t) (hbase : (t 0).data.fsBase = Host.tp) (h : ∀ g, CallOrEnd E e (P g) (Q g)) {k : Nat} (hq : OwnEnd t e P Q (NoReturn t Q E) E (t k)) :
    (∃ p g n, k ≤ p ∧ t p = t k ∧ Entered t e P p g ∧ p ≤ n ∧ NoReturn t Q E p g n) ∨
      ∃ p g n, E (t p) (t k) ∧ Entered t e P p g ∧ p ≤ n ∧ Returned (Q g) (t p).data (t n) ∧ RunsBy Host.exe (Returned (Q g) (t p).data) (t p) (t k) := by
  cases hq with
  | @own p g n h1 h2 _ h3 h4 =>
    refine .inl ?_
    rcases Nat.le_total k p with hk | hk
    · exact ⟨p, g, n, hk, h1, h2, h3, h4⟩
    · have h2' : Entered t e P k g := by rw [Entered, ← h1]; exact h2
      obtain ⟨n', h5, h6⟩ := noReturn_of ht hbase h h2' fun j hj ↦ h1 ▸ h4.2 j (Nat.le_trans hk hj)
      exact ⟨k, g, n', Nat.le_refl _, rfl, h2', h5, h6⟩
  | @other p g n h1 h2 h3 h4 h5 => exact .inr ⟨p, g, n, h1, h2, h3, h4, h5⟩

/-- The end of an own call: a place `p` of the call and a stop `n ≥ p` with no return, or the state itself is a stop. -/
theorem OwnEnd.stop {q : MachineState} (h : OwnEnd t e P Q (NoReturn t Q E) E q) : (∃ p n, t p = q ∧ (t p).pc = e ∧ p ≤ n ∧ E (t p) (t n)) ∨ ∃ p, (t p).pc = e ∧ E (t p) q := by
  cases h with
  | own h1 h2 _ h3 h4 => exact .inl ⟨_, _, h1, h2.1, h3, h4.1⟩
  | other h h2 => exact .inr ⟨_, h2.1, h⟩

end

end ProverX64V3Clmul.DispKit

#guard_axioms ProverX64V3Clmul.DispKit.callOrStop_own
#guard_axioms ProverX64V3Clmul.DispKit.setupsEnd_own
#guard_axioms ProverX64V3Clmul.DispKit.OwnEnd.from
