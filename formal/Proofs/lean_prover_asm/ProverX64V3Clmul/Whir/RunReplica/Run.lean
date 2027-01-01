module

public import ProverX64V3Clmul.Whir.RunReplica.Steps

/-!
# `run_replica`: the whole call

- `RepDone`: what a call leaves. `runReplica_run`: every call from `RepInv` returns, with the model's tile, and writes only the tile and its stack.
-/

namespace ProverX64V3Clmul.Whir.RunReplica

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.SumStrips ProverX64V3Clmul.Whir.FnWalk
open ProverX64V3Clmul.Whir.ChunkWalk (noH)

@[expose] public section

/-- **After the call**: the caller's registers, the model's tile, and each other byte off the call's stack as it was. -/
structure RepDone (R : RepAt) (D : SumData) (c rep : Nat) (m0 : MachineData) (S : Nat) (st : MachineState) : Prop where
  pc : st.pc = retOf m0
  rsp : rspOf st.data = rspOf m0 + 8#64
  saved : ∀ r, calleeSaved r = true → st.data.regs.get64 r = m0.regs.get64 r
  df : st.data.df = false
  kept : Kept m0.dmem st.data.dmem
  same : ∀ q, ¬ repOwn R D q → ¬ scratch m0 S q → (m0.dmem.get? q).isSome → st.data.dmem.get? q = m0.dmem.get? q
  tile : TW R (tw (tileAfter D c rep)) (48 * D.rows) st.data.dmem

end

public section

variable [Host] {R : RepAt} {D : SumData} {c rep k : Nat} {m0 : MachineData} {S : Nat} {tr : MachineState → (MachineState → Prop) → Prop} {rt : Runtime}

/-- **Every call of `run_replica` ends with the model's tile**, on `624` bytes of stack and the C library's. -/
theorem runReplica_run (hp : Placed code k) (hl : ∀ s P, step1Acc (Cx R D m0 S).Rd (Cx R D m0 S).Wr Host.exe s P → tr s P)
    (hmc : ∀ s P, MemCallIn rt.loose (Cx R D m0 S).Rd (Cx R D m0 S).Wr s P → tr s P) (hS : 624 + rt.budget ≤ S) (h : Ok 624 (Cx R D m0 S))
    (h16 : (rspOf m0).toNat % 16 = 8) (hi : RepInv R D c m0.dmem) (hc : c < 64) (hr : rep < 2 ^ D.R)
    (r1 : reg m0 .rdi = R.env) (r2 : reg m0 .rsi = R.tile) (r3 : reg m0 .rdx = BitVec.ofNat 64 (D.rows * 16)) (r4 : reg m0 .rcx = BitVec.ofNat 64 rep) :
    Eventually tr (RepDone R D c rep m0 S) ⟨m0, Host.addrOf k⟩ := by
  have hN := nums hi hc hr
  obtain ⟨b, hb⟩ : ∃ b, padOf m0 = b := ⟨_, rfl⟩
  have hF : (L (pd b)).F ≤ 624 := by cases b <;> decide
  have h' : Ok (L (pd b)).F (Cx R D m0 S) := ⟨h.stk, Nat.le_trans hF h.room, h.df, h.off, h.apart, h.fixMap, h.ownMap⟩
  refine Eventually.bindR (enterAt hp hl hb h' hi h16 r1 r2 r3 r4) fun st1 h1 ↦ ?_
  obtain ⟨g1, h1⟩ := h1
  refine Eventually.bindR (toRows hp hl h' hi hN h1) fun st2 h2 ↦ ?_
  obtain ⟨g2, h2⟩ := h2
  have hr0 := hN.rows0
  refine Eventually.bindR (rows hp hl hmc (by omega) h' hi hN h16 (by rw [hb]) (D.rows - 1) 0 g2 st2 (by omega) h2) fun st3 h3 ↦ ?_
  obtain ⟨g3, h3⟩ := h3
  refine Eventually.bindR (allSteps hp hl h' hi hN hr h3) fun st4 h4 ↦ ?_
  obtain ⟨g4, h4⟩ := h4
  have hC := conOk (m0 := m0) (S := S) hi (pd b)
  have hsA : Shape (L (pd b)) [] [] (cR (pd b)) := sCut
  refine walkAt hl hp h' hC hsA h4 (by simp) noOwn (wR b) (fun lf hk ↦ ?_) fun lf st' hk hm hcs hpc ↦ ?_
  · unfold okR at hk
    split at hk
    · rename_i a hs; rw [hs]; trivial
    · cases hk
  unfold okR at hk
  split at hk
  · rename_i a hs
    rw [hs] at hpc
    obtain ⟨e1, e2, e3, e4, e5⟩ := leave (x := Cx R D m0 S) h4 hm hpc hk
    refine .done _ ⟨e1, e2, e3, e4, by rw [e5]; exact h4.kept, fun q hq hsc hm0 ↦ ?_, ?_⟩
    · rw [e5]
      refine h4.frame q fun hf ↦ ?_
      rcases hf with hf | hf | (hf | ⟨f1, f2⟩) | hf
      · exact hsc (h'.limF hsA h4.fixed hf)
      · exact hf
      · exact hq hf
      · exact hsc ((h'.scr q).2 ⟨f1, by show q.toNat < (rspOf m0).toNat; have : q.toNat + (L (pd b)).F < (rspOf m0).toNat := f2; omega⟩)
      · rw [show m0.dmem.get? q = none from Option.isNone_iff_eq_none.mp hf] at hm0; cases hm0
    · rw [e5]
      have e : tw (tileAfter D c rep) = wSt D c rep D.k := by
        unfold tileAfter
        rw [runReplica_eq _ _ _ _ _ _ _ (by rw [Array.size_replicate]) hN.plan]
      rw [e]; exact h4.p.p
  · cases hk

end

end ProverX64V3Clmul.Whir.RunReplica

#guard_axioms ProverX64V3Clmul.Whir.RunReplica.runReplica_run
