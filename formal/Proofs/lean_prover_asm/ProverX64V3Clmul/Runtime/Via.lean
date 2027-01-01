module

public import ProverX64V3Clmul.Runtime.Ghost.Cfg

/-!
# A run through a cut

`Via tr Stp A R st`: the run from `st` comes to a state at the cut `A` from which it goes on to `R`, or it stops. This is how a statement about the order inside a handler keeps the cut: an
`Eventually` to `R` alone does not say where the run was before.
-/

namespace ProverX64V3Clmul.Runtime

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

/-- **Through the cut `A` to `R`**, or a stop before the cut. -/
@[expose] public def Via (tr : MachineState → (MachineState → Prop) → Prop) (Stp A R : MachineState → Prop) (st : MachineState) : Prop :=
  Eventually tr (fun b ↦ Stp b ∨ A b ∧ Eventually tr R b) st

public section

variable {tr : MachineState → (MachineState → Prop) → Prop} {Stp A A' R R' : MachineState → Prop} {st : MachineState}

theorem Via.mono (h : Via tr Stp A R st) (hA : ∀ b, A b → A' b) (hR : ∀ b, R b → R' b) : Via tr Stp A' R' st :=
  h.monoR fun _ h ↦ h.imp_right fun h ↦ ⟨hA _ h.1, h.2.monoR hR⟩

/-- The run to the end, the cut forgotten. -/
theorem Via.run (h : Via tr Stp A R st) (hS : ∀ b, Stp b → R b) : Eventually tr R st :=
  h.bindR fun b h ↦ h.elim (fun h ↦ .done _ (hS b h)) (·.2)

/-- The run goes on after the end. -/
theorem Via.bind (h : Via tr Stp A R st) (k : ∀ b, R b → Eventually tr R' b) : Via tr Stp A R' st :=
  h.monoR fun _ h ↦ h.imp_right fun h ↦ ⟨h.1, h.2.bindR k⟩

/-- **A walk cut at its call.** A landed walk to a call is the walk to the directive of the call and the call's own step, both in the same `env`: so the state at the call gives `A`, and the proof
after the call stays as it is. -/
theorem walk_via [Host] {E : RunCfg} (hE : E.Ok) {code : List Directive} {k : Nat} (hp : NativeRustcX64.Placed code k) {jt jt' : List (Nat × Nat)} {cuts cuts' : List Nat} {env : Env}
    {i iC r : Nat} {S S1 S2 : SState} {l : Label} (hw : run code jt cuts i S = some [⟨[], S1, .at iC⟩]) (hc : run code jt' cuts' iC S1 = some [⟨[], S2, .call l r⟩]) (hwf : env.WFRo)
    (hret : (Stop.call l r).RetOk env k) (hin : ∀ (d : DataMem) (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      E.Rd d (b + BitVec.ofNat 64 i) ∧ (r ∉ env.roRegions → E.Wr d (b + BitVec.ofNat 64 i))) {st : MachineState} (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data)
    {A R : MachineState → Prop} (hA : ∀ b, b.pc = Host.addrOf (k + iC) → Match env S1 b.data → A b) (cont : ∀ c, (⟨[], S2, .call l r⟩ : Leaf).Holds env k c → Eventually E.tr R c) :
    Via E.tr E.Stp A R st :=
  walkE hE hp hw hwf ⟨trivial, trivial⟩ (fun r b n h i hi ↦ (hin _ r b n h i hi).1) (fun r b n h hr i hi ↦ (hin _ r b n h i hi).2 hr) hpc hm
    ⟨fun b ⟨hm1, _, hpc1⟩ ↦ .done _ (.inr ⟨hA b hpc1 hm1, walkE hE hp hc hwf ⟨hret, trivial⟩ (fun r b n h i hi ↦ (hin _ r b n h i hi).1)
      (fun r b n h hr i hi ↦ (hin _ r b n h i hi).2 hr) hpc1 hm1 ⟨cont, trivial⟩⟩), trivial⟩

/-- A leaf that writes nothing has the memory of the walk's start. -/
theorem mem_same {env : Env} {S : SState} {d : MachineData} [Kraken.Labels] (hm : Match env S d) (hwf : env.WFRo) (hw : writesWithin S [] = true) : d.dmem = env.mem0 :=
  Std.ExtHashMap.ext_getElem? fun p ↦ by
    rw [← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
    exact hm.sameOutside_within hwf hw p fun ⟨_, hq, _⟩ ↦ by cases hq

end

end ProverX64V3Clmul.Runtime
