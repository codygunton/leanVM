module

public import ProverAsm.Runtime.X64.FailStop
public import Elf.X64.Sym.Cfg.Rt
import ProverAsm.Heavy

/-!
# The stop of a failed allocation, with its argument

`stop_call` and `At2.stop_leaf` end a walk at some stop entry (`AtStop`). That does not say which arm of `raw_vec::handle_error` runs: with RDI `0` it reports a capacity
overflow, not a failed allocation. The lemmas here keep what the walk knows of the registers at the call.

- `leaf_site`: a leaf of a cut, with RSP 8 into the frame, has the 8 bytes below RSP that the call writes.
- `stop_call_to`: a walk whose leaves all call reaches a state in `Stp`, given at each callee's entry the leaf's registers.
- `stop_call_fail`: the call of `handle_error` with RDI not `0` is a `FailStop`. `stop_call_alloc`: the call of `handle_alloc_error` is an `AllocStop`.
-/

namespace ProverAsm.Runtime.X64.StopSite

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

/-- The environment of a walk from `stopS` at `d`, its call returning to `ret`: region 0 the 8 bytes below RSP, the registers those of `d`. -/
@[expose] public def siteEnv (d : MachineData) (ret : BitVec 64) : Env :=
  Env.ofMachine d [(rspOf d - 8#64, 8)] (fun _ ↦ 0) ret

public section

variable [Host] {k : Nat}

/-- **A leaf at a stop call's site**: RSP is 8 into region 0 (of more than 8 bytes), so the 8 bytes below it are data memory. -/
theorem leaf_site {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState} {rel : Option (BitVec 64 → Prop)}
    (hA : At2 k m0 fsz Out H A P g st rel) {b : BitVec 64} {n : Nat} (h0 : (A.envAt k g st.data).regions[0]? = some (b, n))
    (hn : 8 < n) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) (hrsp : S.reg .rsp = some (.ptr 0 8)) :
    8 ≤ (rspOf st'.data).toNat ∧ Mapped st'.data.dmem (rspOf st'.data - 8#64) 8 := by
  have hnw := hA.wf.noWrap 0 b n h0
  have hr : rspOf st'.data = b + 8#64 := by
    rw [show rspOf st'.data = _ from hm.regs .rsp _ hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq h0]
    rfl
  have hb8 : (b + 8#64).toNat = b.toNat + 8 := toNat_add_ofNat b 8 (by omega)
  refine ⟨by rw [hr, hb8]; omega, fun i hi ↦ ?_⟩
  rw [hr, BitVec.add_sub_cancel]
  exact hm.kept_ro hA.wf _ (hA.wf.mapped 0 b n h0 i (by omega))

variable {code : List Directive} {jt : List (Nat × Nat)} {d d' : Nat} {st : MachineState}

/-- **A walk from `stopS` whose leaves all call** reaches `Stp`, which each callee's entry has with the leaf's registers. -/
theorem stop_call_to {Stp : MachineState → Prop} {lv : List Leaf} (hp : NativeRustcX64.Placed code k) (hw : run code jt [] d stopS = some lv)
    (hpc : st.pc = Host.addrOf (k + d)) (h8 : 8 ≤ (rspOf st.data).toNat ∧ Mapped st.data.dmem (rspOf st.data - 8#64) 8)
    (hl : ∀ lf ∈ lv, ∃ l, lf.stop = .call l d' ∧ ∀ st' : MachineState, st'.pc = Kraken.label! l →
      Match (siteEnv st.data (Host.addrOf (k + d')).toBitVec) lf.S st'.data → Stp st') :
    Eventually (step1 Host.exe) Stp st := by
  obtain ⟨h8, hmap⟩ := h8
  have hlo : (rspOf st.data - 8#64).toNat = (rspOf st.data).toNat - 8 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  have hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat),
      (siteEnv st.data (Host.addrOf (k + d')).toBitVec).regions[r]? = some (b, n) → r = 0 ∧ b = rspOf st.data - 8#64 ∧ n = 8 := by
    intro r b n hr
    match r, hr with
    | 0, hr =>
      simp only [siteEnv, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr
      exact ⟨rfl, hr.1.symm, hr.2.symm⟩
  have hwf : (siteEnv st.data (Host.addrOf (k + d')).toBitVec).WFRo := by
    refine ⟨fun r b n hr ↦ ?_, fun r b n hr i hi ↦ ?_, fun r r' b b' n n' _ hne hr hr' ↦ ?_⟩
    · obtain ⟨-, rfl, rfl⟩ := hreg r b n hr
      have := (rspOf st.data).isLt
      omega
    · obtain ⟨-, rfl, rfl⟩ := hreg r b n hr
      exact hmap i hi
    · exact absurd ((hreg r b n hr).1.trans (hreg r' b' n' hr').1.symm) hne
  refine walk_cases hp hw hwf (fun lf hlf ↦ ?_) hpc ?_ fun lf hlf st' hh ↦ ?_
  · obtain ⟨l, hs, -⟩ := hl lf hlf
    rw [hs]
    rfl
  · refine match_ofMachine (hregions := ⟨rfl, trivial⟩) ⟨?_, trivial⟩ trivial trivial trivial
    show rspOf st.data = (rspOf st.data - 8#64) + BitVec.ofInt 64 8
    rw [show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel]
  · obtain ⟨l, hs, hstp⟩ := hl lf hlf
    have hok := hh.2.2
    rw [hs] at hok
    exact .done _ (hstp st' hok.1 hh.1)

/-- **A site that calls `raw_vec::handle_error` with RDI not `0`** ends at a failed `Vec` allocation. -/
theorem stop_call_fail {lf : Leaf} (hp : NativeRustcX64.Placed code k) (hw : run code jt [] d stopS = some [lf])
    (hs : lf.stop = .call rawVecHandleErrorLabel d') {v : Sym} (hv : lf.S.reg .rdi = some v)
    (hpc : st.pc = Host.addrOf (k + d)) (h8 : 8 ≤ (rspOf st.data).toNat ∧ Mapped st.data.dmem (rspOf st.data - 8#64) 8)
    (hne : v.eval (siteEnv st.data (Host.addrOf (k + d')).toBitVec) ≠ 0) (href : Host.refuses) : Eventually (step1 Host.exe) FailStop st :=
  stop_call_to (d' := d') hp hw hpc h8 fun lf' hlf ↦ by
    obtain rfl := List.mem_singleton.mp hlf
    exact ⟨_, hs, fun st' h hm ↦ ⟨h, by rw [show reg st'.data .rdi = _ from hm.regs .rdi v hv]; exact hne, href⟩⟩

/-- **A site that calls `alloc::handle_alloc_error`** ends at a failed allocation. -/
theorem stop_call_alloc {lf : Leaf} (hp : NativeRustcX64.Placed code k) (hw : run code jt [] d stopS = some [lf])
    (hs : lf.stop = .call handleAllocErrorLabel d') (hpc : st.pc = Host.addrOf (k + d))
    (h8 : 8 ≤ (rspOf st.data).toNat ∧ Mapped st.data.dmem (rspOf st.data - 8#64) 8) (href : Host.refuses) : Eventually (step1 Host.exe) AllocStop st :=
  stop_call_to (d' := d') hp hw hpc h8 fun lf' hlf ↦ by
    obtain rfl := List.mem_singleton.mp hlf
    exact ⟨_, hs, fun _ h _ ↦ ⟨.inl h, href⟩⟩

end

#guard_axioms leaf_site
#guard_axioms stop_call_fail
#guard_axioms stop_call_alloc

end ProverAsm.Runtime.X64.StopSite
