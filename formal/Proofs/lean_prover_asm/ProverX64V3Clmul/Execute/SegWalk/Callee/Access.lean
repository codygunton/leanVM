module

public import ProverX64V3Clmul.Runtime.Ghost.Cfg

/-!
# The regions of a walk's environment are the run's (x86-64)

`OIn E env`: the run `E` may read every region of `env` and write those that are not read-only. `walk_in`: a walk under `E` from such an environment.
`RAcc`: the same of the regions `rs` that an environment has after its first two.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Callee

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime (RunCfg)

@[expose] public section

/-- **The environment's regions are the run's**, those read-only to read. -/
def OIn (E : RunCfg) (env : Env) : Prop :=
  ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
    E.Rd env.mem0 (b + BitVec.ofNat 64 i) ∧ (r ∉ env.roRegions → E.Wr env.mem0 (b + BitVec.ofNat 64 i))

/-- **The further regions `rs` are the run's in `d`**, those of `ro` to read. -/
def RAcc (E : RunCfg) (d : DataMem) (ro : List Nat) (rs : List (BitVec 64 × Nat)) : Prop :=
  ∀ (r : Nat) (b : BitVec 64) (n : Nat), rs[r]? = some (b, n) → ∀ i < n,
    E.Rd d (b + BitVec.ofNat 64 i) ∧ (r + 2 ∉ ro → E.Wr d (b + BitVec.ofNat 64 i))

end

public section

section
variable {E : RunCfg} {d : DataMem} {ro : List Nat} {b : BitVec 64} {n : Nat}

theorem RAcc.nil : RAcc E d ro [] := fun _ _ _ h ↦ by cases h

theorem RAcc.cons2 {rs : List (BitVec 64 × Nat)} (h0 : ∀ i < n, E.Rd d (b + BitVec.ofNat 64 i) ∧ (2 ∉ ro → E.Wr d (b + BitVec.ofNat 64 i)))
    (h : ∀ (r : Nat) (b : BitVec 64) (n : Nat), rs[r]? = some (b, n) → ∀ i < n,
      E.Rd d (b + BitVec.ofNat 64 i) ∧ (r + 3 ∉ ro → E.Wr d (b + BitVec.ofNat 64 i))) : RAcc E d ro ((b, n) :: rs)
  | 0, _, _, hr => by cases hr; exact h0
  | r + 1, b, n, hr => h r b n hr

/-- One region to read. -/
theorem RAcc.read (h : ∀ i < n, E.Rd d (b + BitVec.ofNat 64 i)) : RAcc E d [2] [(b, n)] :=
  .cons2 (fun i hi ↦ ⟨h i hi, fun h ↦ absurd (List.mem_singleton_self _) h⟩) fun _ _ _ h ↦ by cases h

/-- One region to write. -/
theorem RAcc.own (h : ∀ i < n, E.Rd d (b + BitVec.ofNat 64 i) ∧ E.Wr d (b + BitVec.ofNat 64 i)) : RAcc E d [] [(b, n)] :=
  .cons2 (fun i hi ↦ (h i hi).imp_right fun h _ ↦ h) fun _ _ _ h ↦ by cases h

end

/-- **A walk from an environment whose regions are the run's.** -/
theorem walk_in [Host] {E : RunCfg} (hE : E.Ok) {code : List Directive} {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat} {env : Env}
    (hp : Placed code k) {i : Nat} {S : SState} {lv : List Leaf} (hw : run code jt cuts i S = some lv) (hwf : env.WFRo) (hin : OIn E env)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk env k) lv) {st : MachineState} (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data)
    {R : MachineState → Prop} (cont : AllOf (fun lf ↦ ∀ st', lf.Holds env k st' → Eventually E.tr R st') lv)
    (hd : env.mem0 = st.data.dmem := by rfl) : Eventually E.tr R st :=
  ProverAsm.Runtime.walkE hE hp hw hwf hret (fun r b n hb i hi ↦ hd ▸ (hin r b n hb i hi).1)
    (fun r b n hb hr i hi ↦ hd ▸ (hin r b n hb i hi).2 hr) hpc hm cont

/-- **A call leaf whose callee may stop** where the run may (`RunCfg.SpecStop`). -/
theorem call_in [Host] {E : RunCfg} {env : Env} {k : Nat} {l : Label} {i : Nat} {st : MachineState} {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} {R : MachineState → Prop} (hpc : Stop.Ok env k st (.call l i))
    (hspec : E.SpecStop (Kraken.Labels.label! l) P Q) (hP : P st.data)
    (cont : ∀ st' : MachineState, st'.pc = Host.addrOf (k + i) → rspOf st'.data = rspOf st.data + 8#64 → Q st.data st'.data →
      Eventually E.tr R st')
    (hstop : ∀ st', E.Stp st' → Eventually E.tr R st') : Eventually E.tr R st := by
  obtain ⟨m, pc⟩ := st
  have h1 : pc = Kraken.Labels.label! l := hpc.1
  subst h1
  exact Eventually.bindR (hspec m hP) fun st' h ↦ h.elim (fun h ↦ cont st' (h.1.trans hpc.2) h.2.1 h.2.2) (hstop st')

end

end ProverX64V3Clmul.Execute.SegWalk.Callee
