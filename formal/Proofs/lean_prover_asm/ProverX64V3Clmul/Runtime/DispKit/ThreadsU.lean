module

public import ProverX64V3Clmul.Runtime.DispKit.TopoInit
public import ProverX64V3Clmul.Runtime.DispKit.InitStep

/-!
# Inline pool dispatches: a head without a task test, before the pool's setup (x86-64)

`DispKit.Threads`' site (`map_collect` inlined, its head tests only the threads) entered with `POOL` not
initialized and `TOPOLOGY` initialized. The kit's facts there are `HeadInvU`.

- `HeadInvU.headInv_one`: with one thread they are the kit's `HeadInv` itself, whose pool clause asks two
  threads. A dispatch's serial path therefore needs no pool, and its theorem holds as stated with `POOL`
  not initialized;
- `head_stepTU`: with a head walk of `HeadCodeT`, to the inline path's head (fewer than two threads) or
  `POOL`'s test (`AtPoolU`), from which `poolSetup_step` runs the setup to the lock;
- `disp_spec_atKT`: from the lock after the setup (`AtPoolK`) to a stop or the dispatch's end, for
  `DispCodeT` (`disp_spec_atK` for `DispCode`).
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Trace (eval_load add_ofNat_zero add_ofInt_zero)

public section

/-- **With one thread the head's facts before the pool's setup are the kit's** (`HeadInv`), the
dispatcher's scratch lines `line`: `HeadInv` asks the pool of two threads only. -/
theorem HeadInvU.headInv_one [Kraken.Labels] {K : DispSite} {c : DispCtx} {σ : RtState}
    {line : BitVec 64 × Nat} {d : MachineData} (hU : HeadInvU K c σ line d) (hT : c.X.T < 2) :
    HeadInv K c σ (fun _ ↦ line) d := by
  obtain ⟨-, -, -, -, -, h1⟩ := ProverX64V3Clmul.Runtime.TopologyAt.counts hU.pub.topo
  have e : c.X.T = 1 := by omega
  have hsh : ∀ q, c.X.Shared (fun _ ↦ line) d.dmem q → SharedU c line q := fun q hq ↦ by
    rcases hq with (⟨h2, -⟩ | h | ⟨_, _, h⟩) | h
    · exact absurd h2 (by omega)
    · exact .inr (.inr (.inl h))
    · exact .inl h
    · exact .inr h
  exact
    { fr := hU.fr
      stkMapped := hU.stkMapped
      stackX := fun q hq hs ↦ hU.stackX q hq (hsh q hs)
      stkOwn := hU.stkOwn
      stkGot := hU.stkGot
      rt := hU.rt
      pub := hU.pub
      pool := fun h2 ↦ absurd h2 (by omega)
      tls := by rw [e]; exact hU.tls
      own := fun q hq ↦ ⟨(hU.own q (hsh q hq)).1, fun hn ↦ (hU.own q (hsh q hq)).2 (hn 0 h1)⟩
      mapped := fun q hq ↦ hU.mapped q (hsh q hq)
      linesApart := fun _ _ q hin hf ↦ hU.lineApart q hin (by
        rcases hf with ⟨h2, -⟩ | h | h
        · exact absurd h2 (by omega)
        · exact .inr (.inl h)
        · exact h)
      vt := ⟨hU.vt.1, fun i hi ↦ ⟨(hU.vt.2 i hi).1, fun hs ↦ (hU.vt.2 i hi).2.1 (hsh _ hs)⟩⟩ }

variable [Host] {code : List Directive} {K : DispSite} {rs : List (Reg64 × Sym)} {k : Nat}
  {c : DispCtx} {n : Nat}

/-- **The head without a task test, before the pool's setup** (`head_stepT` from `AtHeadU`): `IN_TASK`
clear and `TOPOLOGY` initialized, `2 ≤ n` the site's, to the inline path (fewer than two threads) or
`POOL`'s test. -/
theorem head_stepTU (H : HeadCodeT code K rs) (hp : Placed code k) {st : MachineState}
    (h : AtHeadU K k c n st) (hn2 : 2 ≤ n) :
    Eventually (step1 Host.exe) (fun st' ↦ (AtInlU K k c rs st.data st' ∧ c.X.T % 2 ^ 64 < 2) ∨
      AtPoolU K rs k c H.pool n st.data st') st := by
  obtain ⟨perf, eff, hperf, heff, hTT, -⟩ := ProverX64V3Clmul.Runtime.TopologyAt.counts h.topo
  have hitS : (st.data.dmem.get? c.X.it).isSome := by
    have := h.inTask.1 0 (by decide)
    rwa [add_ofNat_zero] at this
  have hwf : (K.headEnv c st.data).WFRo := headEnv_wf h.fr h.frMapped hitS
    (ProverX64V3Clmul.Runtime.TopologyAt.mapped h.topo) h.topoNw h.frIt h.frTopo
    fun hx ↦ h.itStatics (.inl hx)
  have hm0 : Match (K.headEnv c st.data) K.headS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, trivial⟩ trivial
      ⟨?_, trivial⟩
    · show rspOf st.data = c.base + BitVec.ofInt 64 16
      exact h.rsp
    · show K.itS.eval (K.headEnv c st.data) = c.X.it + BitVec.ofInt 64 0
      rw [add_ofInt_zero]
      exact h.it
  have c_it : cIT.eval (K.headEnv c st.data) = false := by
    have hL : (K.headEnv c st.data).load 1 0 1 = BitVec.ofNat 64 0 := eval_load (by
      show WordAt st.data.dmem (c.X.it + BitVec.ofNat 64 0) 1 0
      rw [add_ofNat_zero]; exact h.inTask)
    show (!CmpOp.apply .eq .W8 ((K.headEnv c st.data).load 1 0 1) (BitVec.ofNat 64 0)) = false
    rw [hL]; decide
  have c_topo : cTopo.eval (K.headEnv c st.data) = false := by
    have hL : (K.headEnv c st.data).load 2 16 4 = BitVec.ofNat 64 0 := eval_load (by
      show WordAt st.data.dmem (addrOf topologyLabel + BitVec.ofNat 64 16) 4 0
      exact ProverX64V3Clmul.Runtime.TopologyAt.once h.topo)
    show (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 ((K.headEnv c st.data).load 2 16 4)
      ((K.headEnv c st.data).load 2 16 4)) (BitVec.ofNat 64 0)) = false
    rw [hL]; decide
  have c_P := H.cP_eval (K.headEnv c st.data) perf eff
    (eval_load (by
      show WordAt st.data.dmem (addrOf topologyLabel + BitVec.ofNat 64 0) 8 perf
      rw [add_ofNat_zero]; exact hperf))
    (eval_load (by
      show WordAt st.data.dmem (addrOf topologyLabel + BitVec.ofNat 64 8) 8 eff
      exact heff))
  have hbad : ∀ x ∈ headBadT, x.1.eval (K.headEnv c st.data) = !x.2 := by
    intro x hx
    simp only [headBadT, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact c_it
    · exact c_topo
  refine walk_cases hp H.wH hwf (leavesOk_retOk H.ok) h.pc hm0 fun lf hlf st' h' ↦ ?_
  obtain ⟨hm', hcs, hpc'⟩ := h'
  have hg := leaf_good H.ok hbad hlf hcs
  simp only [headGoodT, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hg
  rcases hg with ⟨⟨hst, hc⟩, hok⟩ | ⟨⟨⟨hst, hc⟩, hok⟩, hokD⟩
  · rw [hst] at hpc'
    have hz : H.cP.eval (K.headEnv c st.data) = false := mem_of_allOf hcs hc
    rw [c_P] at hz
    obtain ⟨g1, g2, g3, g4⟩ := leaf_postU h.fr h.df h.it hwf hok hm'
    refine .done _ (.inl ⟨⟨hpc', g1, g2, g3, g4⟩, ?_⟩)
    rw [hTT, Nat.add_comm perf eff]
    exact Nat.lt_of_not_le (of_decide_eq_false hz)
  · rw [hst] at hpc'
    have hz : H.cP.eval (K.headEnv c st.data) = true := mem_of_allOf hcs hc
    rw [c_P] at hz
    have h2 := of_decide_eq_true hz
    obtain ⟨g1, g2, g3, g4⟩ := leaf_postU h.fr h.df h.it hwf hok hm'
    have hle : (eff + perf) % 2 ^ 64 ≤ eff + perf := Nat.mod_le _ _
    exact .done _ (.inr ⟨hpc', hn2, by omega, g1, g2, g3, g4, datU h hokD hm'⟩)

variable {lines : Nat → BitVec 64 × Nat} {σc : RtState} {sh : MachineState}

/-- **A dispatch from the lock after `POOL`'s setup** (`disp_spec_atK` for `DispCodeT`): to a stop in `Stp`
or the dispatch's end, against the head `sh`. -/
theorem disp_spec_atKT {Stp : MachineState → Prop} (D : DispCodeT code K) (hp : Placed code k)
    {s : Nat} {lv : List Leaf} (hw : run code D.O.jt D.O.cuts s (lockS K.fsz) = some lv)
    (hok : leavesOk (openGood K D.rs D.O.pR D.O.kr D.O.op) lockBad lv = true)
    {Sd : Nat} (hSd : Sd + drainFrame + 8 ≤ c.S)
    {Bf : BitVec 64 → Prop} (hBf : ∀ q, Bf q → ¬ K.Stk c q ∧ ¬ c.X.Shared lines sh.data.dmem q)
    {Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop}
    (H : HeadThere K c σc lines sh.data) (hrun : PoolRun Stp D.O k c n Sd σc lines Bf Val sh.data)
    {st : MachineState} (h : AtPoolK K D.rs k c σc lines s n sh st) :
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨
      ∃ σ' lines', AtDoneK K k c σc lines Bf Val sh.data σ' lines' st') st :=
  pool_end D.O hp h.head H hSd hBf hrun hw hok h.pool

end

#guard_axioms HeadInvU.headInv_one
#guard_axioms head_stepTU
#guard_axioms disp_spec_atKT

end ProverX64V3Clmul.DispKit
