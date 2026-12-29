module

public import ProverX64V3Clmul.Runtime.DispKit.InitCall
import ProverAsm.Heavy

/-!
# `POOL`'s test with the pool set up

`once_step`: from `POOL`'s test with its `Once` word `0` the code goes to the lock's directive, with memory, the
registers and the direction flag unchanged. It is
the other side of the walk of `init_step`: the leaf of the setup's call is refuted.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Pool.GPowers (keepsAll reg_of_keepsAll)
open ProverX64V3Clmul.Trace (writesIn get?_of_unwritten eval_load)

@[expose] public section

/-- **`POOL`'s test's leaves with the pool set up**: each at a cut or at the setup's call `l`; each at the lock's
directive `s` with nothing written and `kr` kept, or one that a `Once` word `0` refutes. -/
def doneOk (l : Label) (kr : List Reg64) (back s : Nat) (lv : List Leaf) : Bool :=
  lv.all fun lf ↦ (stopIsAt lf.stop || decide (lf.stop = .call l back)) &&
    (decide ((cOnce, true) ∈ lf.conds) ||
      decide (lf.stop = .at s) && decide (lf.S.reg .rsp = some (.ptr 0 16)) && writesIn [] lf.S && keepsAll lf.S kr)

end

public section

variable [Host] {code : List Directive} {k : Nat}

/-- **`POOL`'s test with the pool set up**: to the lock's directive `s'`. -/
theorem once_step (hp : Placed code k) {jt : List (Nat × Nat)} {cuts : List Nat} {s back s' fsz : Nat} {l : Label}
    {kr : List Reg64} {lv : List Leaf}
    (hw : run code jt cuts s (onceS fsz) = some lv) (hok : doneOk l kr back s' lv = true) {base : BitVec 64}
    (hnw : NoWrap base fsz)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + s)) (hrsp : rspOf st.data = base + 16#64)
    (hmap : Mapped st.data.dmem base fsz)
    (hPnw : NoWrap (addrOf poolLabel) 12) (hPmap : Mapped st.data.dmem (addrOf poolLabel) 12)
    (hap : Apart base fsz (addrOf poolLabel) 12)
    (hun : WordAt st.data.dmem (addrOf poolLabel + BitVec.ofNat 64 8) 4 0) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + s') ∧ rspOf st'.data = base + 16#64 ∧
      (∀ q, st'.data.dmem.get? q = st.data.dmem.get? q) ∧ (∀ r ∈ kr, reg st'.data r = reg st.data r) ∧
          st'.data.df = st.data.df) st := by
  set env : Env := { Env.ofMachine st.data [(base, fsz), (addrOf poolLabel, 12)] (fun _ ↦ 0)
    (Host.addrOf (k + back)).toBitVec with roRegions := [1] } with henv
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨hmap, hnw⟩, ⟨hPmap, hPnw⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne h1 h2
    have hr2 : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
    have hr2' : r' < 2 := (List.getElem?_eq_some_iff.mp h2).1
    have hr0 : r = 0 := by
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    subst hr0
    obtain rfl : r' = 1 := by omega
    cases h1
    cases h2
    exact hap
  have hm0 : Match env (onceS fsz) st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
    show rspOf st.data = base + BitVec.ofInt 64 16
    exact hrsp
  have hLonce : cOnce.eval env = false := by
    have hl : env.load 1 8 4 = BitVec.ofNat 64 0 := eval_load hun
    show (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (env.load 1 8 4) (env.load 1 8 4)) (BitVec.ofNat 64 0)) = false
    rw [hl]
    decide
  have hret : ∀ lf ∈ lv, lf.stop.RetOk env k := fun lf hlf ↦ by
    have h1 := List.all_eq_true.mp hok lf hlf
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h1
    rcases h1.1 with h | h
    · exact retOk_of_stopIsAt h
    · rw [h]; rfl
  refine walk_cases hp hw hwf hret hpc hm0 fun lf hlf st1 h1 ↦ ?_
  obtain ⟨hm1, hcs, hpc1⟩ := h1
  have hg := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp hok lf hlf)
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hg
  rcases hg.2 with hbad | ⟨⟨⟨hstop, hrsp1⟩, hwi⟩, hkeep⟩
  · have h := mem_of_allOf hcs hbad
    simp only at h
    rw [hLonce] at h
    cases h
  rw [hstop] at hpc1
  refine .done _ ⟨hpc1, ?_, fun q ↦ ?_, fun r hr ↦ ?_, hm1.df⟩
  · exact (hm1.regs .rsp _ hrsp1).trans (by
      show base + BitVec.ofInt 64 16 = base + 16#64
      rfl)
  · exact get?_of_unwritten hm1 hwf hwi fun r hr ↦ by cases hr
  · exact reg_of_keepsAll (fun r v h ↦ hm1.regs r v h) hkeep hr

end

#guard_axioms once_step

end ProverX64V3Clmul.DispKit
