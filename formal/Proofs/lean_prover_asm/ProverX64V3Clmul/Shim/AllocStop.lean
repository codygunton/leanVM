module

public import Elf.X64.Sym.Cfg.Rt
public import ProverX64V3Clmul.Shim.Spec

/-!
# A walk that ends in a call of an allocation failure's entry

`stop_callAlloc` and `stop_leafAlloc`: `Cfg.stop_call` and `Cfg.At2.stop_leaf`, which end at some stop entry
(`AtStop`), for walks whose calls are all of `allocFailureEntries`: they end at an allocation failure (`AtAllocFailure`),
as `SpecOrAlloc` asks.
-/

namespace ProverX64V3Clmul.Shim

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement (AtAllocFailure allocFailureEntries)

public section

variable [Host] {k : Nat}

/-- **An allocation failure's call from a walk's leaves** (`stop_call`): from a state at `d` whose 8 bytes below RSP are
data memory, a walk from `stopS` whose leaves all call one of `allocFailureEntries`, returning to `d'`. -/
theorem stop_callAlloc {code : List Directive} {jt : List (Nat × Nat)} (hp : Placed code k) {d d' : Nat}
    {lv : List Leaf} (hw : run code jt [] d stopS = some lv)
    (hl : ∀ lf ∈ lv, ∃ l ∈ allocFailureEntries, lf.stop = .call l d') {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + d)) (h8 : 8 ≤ (rspOf st.data).toNat)
    (hmap : Mapped st.data.dmem (rspOf st.data - 8#64) 8) :
    Eventually (step1 Host.exe) AtAllocFailure st := by
  let env := Env.ofMachine st.data [(rspOf st.data - 8#64, 8)] (fun _ => 0) (Host.addrOf (k + d')).toBitVec
  have hlo : (rspOf st.data - 8#64).toNat = (rspOf st.data).toNat - 8 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  have hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) →
      r = 0 ∧ b = rspOf st.data - 8#64 ∧ n = 8 := by
    intro r b n hr
    match r, hr with
    | 0, hr =>
      simp only [env, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr
      exact ⟨rfl, hr.1.symm, hr.2.symm⟩
  have hwf : env.WFRo := by
    refine ⟨fun r b n hr => ?_, fun r b n hr i hi => ?_, fun r r' b b' n n' _ hne hr hr' => ?_⟩
    · obtain ⟨-, rfl, rfl⟩ := hreg r b n hr
      have := (rspOf st.data).isLt
      omega
    · obtain ⟨-, rfl, rfl⟩ := hreg r b n hr
      exact hmap i hi
    · exact absurd ((hreg r b n hr).1.trans (hreg r' b' n' hr').1.symm) hne
  refine walk_cases hp hw hwf (fun lf hlf => ?_) hpc ?_ fun lf hlf st' hh => ?_
  · obtain ⟨l, -, hs⟩ := hl lf hlf
    rw [hs]
    rfl
  · refine match_ofMachine (hregions := ⟨rfl, trivial⟩) ⟨?_, trivial⟩ trivial trivial trivial
    show rspOf st.data = (rspOf st.data - 8#64) + BitVec.ofInt 64 8
    rw [show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel]
  · obtain ⟨l, hle, hs⟩ := hl lf hlf
    have hok := hh.2.2
    rw [hs] at hok
    exact .done _ ⟨l, hle, hok.1⟩

/-- **A leaf at an allocation failure's call** (`At2.stop_leaf`), RSP 8 into region 0 (of more than 8 bytes). -/
theorem stop_leafAlloc {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {rel : Option (BitVec 64 → Prop)}
    (hA : At2 k m0 fsz Out H A P g st rel)
    {b : BitVec 64} {n : Nat} (h0 : (A.envAt k g st.data).regions[0]? = some (b, n)) (hn : 8 < n)
    {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) (hrsp : S.reg .rsp = some (.ptr 0 8))
    {d : Nat} (hs : ∀ st : MachineState, st.pc = Host.addrOf (k + d) → 8 ≤ (rspOf st.data).toNat →
      Mapped st.data.dmem (rspOf st.data - 8#64) 8 → Eventually (step1 Host.exe) AtAllocFailure st)
    (hpc : st'.pc = Host.addrOf (k + d)) : Eventually (step1 Host.exe) AtAllocFailure st' := by
  have hnw := hA.wf.noWrap 0 b n h0
  have hr : rspOf st'.data = b + 8#64 := by
    rw [show rspOf st'.data = _ from hm.regs .rsp _ hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq h0]
    rfl
  have hb8 : (b + 8#64).toNat = b.toNat + 8 := toNat_add_ofNat b 8 (by omega)
  refine hs st' hpc (by rw [hr, hb8]; omega) fun i hi => ?_
  rw [hr, BitVec.add_sub_cancel]
  exact hm.kept_ro hA.wf _ (hA.wf.mapped 0 b n h0 i (by omega))

end

end ProverX64V3Clmul.Shim
