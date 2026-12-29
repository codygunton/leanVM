module

public import ProverX64V3Clmul.Runtime.Ghost.FnsDef
public import ProverAsm.Runtime.RegsIn

/-!
# Part of `Acc` (x86-64)

Declarations of `ProverX64V3Clmul.Runtime.Ghost.Acc`:
`walkA`, `live_at`, `Acc`.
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

end

end ProverAsm.Runtime
