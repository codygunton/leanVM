module

public import ProverX64V3Clmul.Runtime.Ghost.Fns
public import ProverAsm.Runtime.RegsIn

/-!
# What a walk without a library call takes of its run (x86-64)

`RunCfg.Acc`: the part of `RunCfg.Ok` that says which steps and bytes a run takes, without the C library's contracts. A function that only passes its callees'
contracts on needs no more, so the program's own run is one without any contract (`seqCfg_acc`, `seqStopCfg_acc`).

- `At2.walkA`, `RunCfg.Acc.exec`: a walk from a cut, and a block, whose regions are the run's bytes.
- `RunCfg.Acc.live_at`: a byte of a live block that the call may write is the run's (`Thaw`).
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- **The steps and the bytes that the run `E` takes** (`RunCfg.Ok`). -/
structure RunCfg.Acc [Host] (E : RunCfg) : Prop where
  run : ∀ s P, Eventually (step1Acc (E.Rd s.data.dmem) (E.Wr s.data.dmem) Host.exe) P s → Eventually E.tr P s
  stk : ∀ d q, E.Stk q → E.Rd d q ∧ E.Wr d q
  live : ∀ σ d, E.rt.Inv σ d → LiveApart σ d → ∀ q, InWords σ.live q → E.Rd d q ∧ (¬ E.Frozen d q → E.Wr d q)
  got : ∀ d, ∀ l ∈ runtimeSyms, l ≠ "__tls_get_addr" → ∀ q, InRange (gotAddr l) 8 q → E.Rd d q

end

public section

variable [Host] {E : RunCfg}

theorem RunCfg.Ok.acc (h : E.Ok) : E.Acc := ⟨h.run, h.stk, h.live, h.got⟩

/-- The program's own run. -/
theorem seqCfg_acc (rt : Runtime) : (seqCfg rt).Acc :=
  ⟨fun _ _ h ↦ h.step1, fun _ _ _ ↦ ⟨trivial, trivial⟩, fun _ _ _ _ _ _ ↦ ⟨trivial, fun _ ↦ trivial⟩, fun _ _ _ _ _ _ ↦ trivial⟩

theorem seqStopCfg_acc (rt : Runtime) : (seqStopCfg rt).Acc :=
  ⟨fun _ _ h ↦ h.step1, fun _ _ _ ↦ ⟨trivial, trivial⟩, fun _ _ _ _ _ _ ↦ ⟨trivial, fun _ ↦ trivial⟩, fun _ _ _ _ _ _ ↦ trivial⟩

/-- **A byte of a live block that the call at `m` may write is the run's**, while the call wrote only what it may. -/
theorem RunCfg.Acc.live_at (hE : E.Acc) {σ σ' : RtState} {S : Nat} {m : MachineData} {X : BitVec 64 → Prop} {d : DataMem} (ht : Thaw E σ S m X)
    (hs : SameOutside m.dmem d (CallW σ S m X)) (hinv : E.rt.Inv σ' d) (hla : LiveApart σ' d) {q : BitVec 64} (hq : InWords σ'.live q)
    (hw : CallW σ S m X q) : E.Rd d q ∧ E.Wr d q :=
  (hE.live σ' d hinv hla q hq).imp_right fun h ↦ h (ht d hs q hw)

/-- **A walk from a cut whose regions are the run's** (`At2.walkE`). -/
theorem _root_.NativeRustcX64.Sym.Cfg.At2.walkA (hE : E.Acc) {code : List Directive} {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat} {m0 : MachineData}
    {fsz : Nat} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} {rel : Option (BitVec 64 → Prop)} (hp : NativeRustcX64.Placed code k) (hA : At2 k m0 fsz Out H A P g st rel)
    (hin : A.In (E.Rd st.data.dmem) (E.Wr st.data.dmem) g) {lv : List Leaf} (hw : Sym.run code jt cuts A.i A.S = some lv)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g st.data) k) lv) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k g st.data) k st' → Eventually E.tr R st') lv) : Eventually E.tr R st := by
  obtain ⟨d, pc⟩ := st
  have hpc := hA.pc
  simp only at hpc
  subst hpc
  exact Eventually.bindR (hE.run ⟨d, _⟩ _ (run_reachesAcc hp hw hA.wf (fun _ h ↦ mem_of_allOf hret h) hA.m (hin.rd _ _) (hin.wr _ _)))
    fun st ⟨lf, hlf, h⟩ ↦ mem_of_allOf cont hlf st h

/-- **A walk whose environment is of the run's bytes** (`walk_thenIn`). -/
theorem RunCfg.Acc.walk (hE : E.Acc) {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} {k : Nat} {env : Env}
    (hp : NativeRustcX64.Placed code k) {i : Nat} {S : SState} {lv : List Leaf} (hw : Sym.run code jt cuts i S = some lv) (hwf : env.WFRo)
    {st : MachineState} (hin : EnvIn (E.Rd st.data.dmem) (E.Wr st.data.dmem) env) (hret : AllOf (fun lf ↦ lf.stop.RetOk env k) lv)
    (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds env k st' → Eventually E.tr R st') lv) : Eventually E.tr R st := by
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  exact Eventually.bindR (hE.run ⟨d, _⟩ _ (run_reachesAcc hp hw hwf (fun _ h ↦ mem_of_allOf hret h) hm (fun r b n hr i hi ↦ (hin r b n hr i hi).1)
    fun r b n hr hn i hi ↦ (hin r b n hr i hi).2 hn)) fun st ⟨lf, hlf, h⟩ ↦ mem_of_allOf cont hlf st h

/-- **A block whose regions are the run's.** -/
theorem RunCfg.Acc.exec (hE : E.Acc) {env : Env} {ds : List Directive} {k : Nat} {S S' : SState} {x : Exit} {st : MachineState} {R : MachineState → Prop}
    (hk : ds.IsInfixAt Host.prog k) (hx : Sym.exec ds S = some (S', x)) (hwf : env.WFRo) (hin : EnvIn (E.Rd st.data.dmem) (E.Wr st.data.dmem) env)
    (hret : ∀ l, x = .call l → env.ret = (Host.addrOf (k + ds.length)).toBitVec) (hpc : st.pc = Host.addrOf k) (hm : Match env S st.data)
    (cont : ∀ st', Match env S' st'.data → PcOk env x (Host.addrOf (k + ds.length)) st' → Eventually E.tr R st') : Eventually E.tr R st := by
  obtain ⟨m, pc⟩ := st
  simp only at hpc
  subst hpc
  exact Eventually.bindR (hE.run ⟨m, _⟩ _ (exec_soundAcc hk hx hwf hret hm (fun r b n hr i hi ↦ (hin r b n hr i hi).1)
    fun r b n hr hn i hi ↦ (hin r b n hr i hi).2 hn)) fun st' h ↦ cont st' h.1 h.2

end

end ProverAsm.Runtime
