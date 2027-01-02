module

public import ProverAsm.Runtime.X64.PlacedBut
import ProverAsm.Heavy

/-!
# Runs of one kind (x86-64)

The proofs of a function's stretch join walks and calls. They use three facts on "a run from here comes to `P`": it holds where `P` does, it goes on from a state of `P`, and the executor's walks are such runs. So a proof can serve two meanings of "a run comes to `P`":

- each run of the machine does (`Eventually`, `RunKit.ev`);
- one given execution does, with a condition on the places that it passes (`Way`, in `Runtime/FirstRun.lean`).

`RunKit Rn`: the first two facts for `Rn`. `WalkIn Rn`: the third, at a place of the code. `WalkFrom.walkIn`: it is `WalkFrom` for `Eventually`.
-/

namespace NativeRustcX64.Sym

@[expose] public section

/-- **`Rn P s`, "a run from `s` comes to `P`", can be joined.** -/
structure RunKit (Rn : (MachineState → Prop) → MachineState → Prop) : Prop where
  done : ∀ {P : MachineState → Prop} {s : MachineState}, P s → Rn P s
  bind : ∀ {P Q : MachineState → Prop} {s : MachineState}, Rn P s → (∀ t, P t → Rn Q t) → Rn Q s

/-- **Each walk that the executor finds from the directive `i` is a run, in the sense `Rn`, to one of its leaves** (`WalkFrom` for `Rn`). -/
def WalkIn [Host] (Rn : (MachineState → Prop) → MachineState → Prop) (code : List Directive) (k : Nat) (jt : List (Nat × Nat)) (cuts : List Nat) (i : Nat) : Prop :=
  ∀ {env : Env} {S : SState} {lv : List Leaf}, run code jt cuts i S = some lv → env.WFRo → (∀ lf ∈ lv, lf.stop.RetOk env k) → ∀ {st : MachineState}, st.pc = Host.addrOf (k + i) → Match env S st.data →
    ∀ {P : MachineState → Prop}, (∀ lf ∈ lv, ∀ st', lf.Holds env k st' → Rn P st') → Rn P st

end

public section

theorem RunKit.mono {Rn : (MachineState → Prop) → MachineState → Prop} (kit : RunKit Rn) {P Q : MachineState → Prop} {s : MachineState} (h : Rn P s) (f : ∀ t, P t → Q t) : Rn Q s := kit.bind h fun t ht ↦ kit.done (f t ht)

theorem RunKit.ev [Host] : RunKit (Eventually (step1 Host.exe)) := ⟨fun h ↦ .done _ h, fun h f ↦ NativeRustcX64.Eventually.bind h f⟩

theorem WalkFrom.walkIn [Host] {code : List Directive} {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat} {i : Nat} (h : WalkFrom code k jt cuts i) : WalkIn (Eventually (step1 Host.exe)) code k jt cuts i :=
  fun hw hwf hret _ hpc hm _ cont ↦ h hw hwf hret hpc hm cont

theorem _root_.NativeRustcX64.Placed.walkIn [Host] {code : List Directive} {k : Nat} (hp : Placed code k) {jt : List (Nat × Nat)} {cuts : List Nat} (i : Nat) : WalkIn (Eventually (step1 Host.exe)) code k jt cuts i := WalkFrom.walkIn (hp.walkFrom i)

/-- **The walk, in the form of `walk_then`.** -/
theorem WalkIn.then [Host] {Rn : (MachineState → Prop) → MachineState → Prop} {code : List Directive} {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat} {i : Nat} (h : WalkIn Rn code k jt cuts i) {env : Env} {S : SState} {lv : List Leaf}
    (hw : run code jt cuts i S = some lv) (hwf : env.WFRo) (hret : AllOf (fun lf ↦ lf.stop.RetOk env k) lv) {st : MachineState} (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data) {P : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds env k st' → Rn P st') lv) : Rn P st :=
  h hw hwf (fun _ hl ↦ mem_of_allOf hret hl) hpc hm fun _ hl ↦ mem_of_allOf cont hl

end

end NativeRustcX64.Sym
